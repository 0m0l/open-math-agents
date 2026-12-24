import OMAStatements.S_arxiv_2602_19989
open Bool renaming false_eq_true → 𝓢
open Finset renaming mem_filter → 𝒜,univ → 𝒝,mem_univ → 𝒞,mem_image → 𝒠,disjoint_left → 𝒢,mem_range → 𝒣,card_le_card → 𝒤,card_image_of_injective → 𝒦,mem_union_left → 𝒩,card_le_card_of_injOn → 𝒯,mem_image_of_mem → 𝒰,range → 𝒱,mem_coe → 𝒳,sum_empty → 𝒴,mem_insert → 𝒵,mem_union_right → 𝒶,card_image_le → 𝒷,mem_union → 𝒸,disjoint_of_subset_left → 𝒹,sum_le_sum → 𝒺,subset_union_left → 𝒻,sum_congr → 𝒼,mem_erase → 𝒾,card_erase_of_mem → 𝒿,card_image_of_injOn → 𝓁,mem_sdiff → 𝓂,sum_const → 𝓅,mem_powerset → 𝓆,mem_biUnion → 𝓇,card_union_le → 𝓈,card_univ → 𝓊,disjoint_of_subset_right → 𝓋,erase_eq_of_notMem → 𝓍,mem_insert_of_mem → 𝓎,sum_bij → 𝓏,mem_product → 𝓐,sum_image → 𝓑,add_sum_erase → 𝓓,subset_union_right → 𝓔,sum_union → 𝓖,card_pos → 𝓗,disjoint_filter → 𝓘,sum_mul → 𝓜,card_range → 𝓠,notMem_empty → 𝓣,inter_eq_left → 𝓥,card_biUnion_le → 𝓦,card_bij → 𝓨,mem_singleton → 𝓩,card_union_of_disjoint → 𝓪,card_sdiff → 𝓬,subset_univ → 𝓭,card_erase_add_one → 𝓲,card_eq_zero → 𝓳,sum_subset → 𝓴,sum_insert → 𝓵,nonempty_iff_ne_empty → 𝓸,length_sort → 𝓹,mem_compl → 𝓺,mem_of_mem_erase → 𝓻,card_sdiff_add_card_inter → 𝓾,mem_singleton_self → 𝓿,abs_sum_le_sum_abs → 𝔀,mem_inter → 𝔁,image_union → 𝔂,card_filter → 𝔃,sum_add_sum_compl → 𝔅,mem_map → 𝔆,sum_neg_distrib → 𝔈,card_eq_one → 𝔋,disjoint_empty_left → 𝔌,inter_subset_right → 𝔏,mem_toList → 𝔐,compl_univ → 𝔑,not_nonempty_iff_eq_empty → 𝔓,erase_subset → 𝔗,mul_sum → 𝔘,card_filter_le → 𝔛,card_compl → 𝔝,sum_eq_single → 𝔞,sdiff_subset → 𝔡,empty_subset → 𝔢,card_product → 𝔣,card_powersetCard → 𝔤,mem_sort → 𝔥,mem_powersetCard → 𝔧,mem_insert_self → 𝔫,card_insert_le → 𝔳,sum_singleton → 𝔵,pairwise_sort → 𝔶,filter_subset → 𝔷,exists_subset_card_eq → 𝔺,notMem_erase → 𝕀,insert_union → 𝕁,insert_erase → 𝕂,card_biUnion → 𝕃,sum_eq_zero → 𝕅,disjoint_union_left → 𝕆,sort_nodup → 𝕉,card_empty → 𝕊,sum_pair → 𝕐,max'_mem → 𝕑,le_max' → 𝕖,subset_insert → 𝕗,length_toList → 𝕘,union_subset → 𝕙,union_empty → 𝕜,union_assoc → 𝕝,sum_biUnion → 𝕞,mem_offDiag → 𝕟,sum_nonneg → 𝕣,sum_le_univ_sum_of_nonneg → 𝕤,disjoint_biUnion_right → 𝕨,min'_mem → 𝕪,union_sdiff_of_subset → 𝕫,card_insert_of_notMem → 𝕬,singleton_subset_iff → 𝕮,disjoint_insert_left → 𝕯,disjoint_empty_right → 𝕰,sum_pos → 𝕲,sum_neg → 𝕳,min'_le → 𝕴,union_subset_union → 𝕶,prod_mul_distrib → 𝕹,insert_eq_of_mem → 𝕺,sum_add_distrib → 𝖁,sum_const_zero → 𝖄,sdiff_disjoint → 𝖅,disjoint_right → 𝖆,biUnion_subset → 𝖇,nodup_toList → 𝖌,card_le_univ → 𝖍,union_comm → 𝖖,prod_const → 𝖗,sum_sdiff → 𝖜,card_pair → 𝖝,card_map → Ā,sum_map → Ă,mem_Ico → ă,sum_sub_distrib → ė,sum_range_succ → Ę,sum_nonpos → ę,sum_le_sum_of_subset → Ě,sum_comm → ě,subset_biUnion_of_mem → Ĝ,singleton_nonempty → ĝ,sdiff_union_of_subset → Ğ,sdiff_subset_sdiff → ğ,prod_range_succ' → Ġ,prod_range_succ → ġ,prod_le_prod' → Ģ,one_lt_card → ģ,not_nonempty_empty → Ĥ,mem_sigma → ĥ,insert_subset_insert → Ħ,insert_subset → ħ,image_subset_image → Ĩ,exists_max_image → ĩ,eq_empty_iff_forall_notMem → Ī,disjoint_union_right → ī,disjoint_sdiff → Ĭ,disjoint_biUnion_left → ĭ,card_sigma → Į,card_erase_le → į,card_eq_two → İ,card_attach → ı,card → Ĳ,Ico → ĳ
open Fintype renaming card → 𝒡,bijective_iff_injective_and_card → 𝓃,card_fin → 𝓉,card_congr → 𝓛,equivOfCardEq → 𝓡,card_perm → 𝓫,card_coe → 𝔉,sum_prod_type_right → 𝕄,card_prod → 𝕡,card_bool → 𝕢,sum_prod_type → 𝖀,card_pos_iff → 𝖃,exists_ne_map_eq_of_card_lt → Ē,card_option → ē,card_fun → Ĕ,card_eq_zero_iff → ĕ
open Function renaming update → 𝒧,Injective → 𝓀,update_self → 𝓌,update_of_ne → 𝓧,onFun → 𝖛
open Function.Embedding renaming coeFn_mk → 𝕕
open Int renaming natCast_nonneg → 𝔩,cast → 𝕎,cast_sum → 𝕧,emod_eq_of_lt → ā,cast_zero → Ċ
open List renaming mem_toFinset → 𝒬,pairwise_cons → 𝒭,toFinset_card_of_nodup → 𝒲,getElem_mem → 𝒽,mem_cons → 𝓄,mem_append → 𝓙,pairwise_append → 𝓚,mem_singleton → 𝓮,sum_append → 𝓯,mem_reverse → 𝓰,cons_append → 𝓱,sum_toFinset → 𝓶,take_append_of_le_length → 𝓷,take_length → 𝓼,length_take → 𝔊,take_append_drop → 𝔎,pairwise_iff_getElem → 𝔒,getElem_take → 𝔕,mem_iff_getElem → 𝔖,sum_singleton → 𝔙,sum_cons → 𝔜,ext_getElem → 𝔟,nodup_cons → 𝔦,nodup_nil → 𝔭,nodup_append → 𝔮,getElem_ofFn → 𝔯,take_of_length_le → 𝔰,length_singleton → 𝔴,sum_ofFn → 𝔸,nodup_singleton → 𝔹,length_append → 𝕈,not_mem_nil → 𝕍,sum_nonneg → 𝕓,mem_map → 𝕥,getLast_map → 𝕩,getElem_append_right → 𝕸,head_map → 𝕼,getElem_append_left → 𝕿,pairwise_singleton → 𝖂,mem_of_mem_take → 𝖏,mem_of_mem_drop → 𝖐,getElem_reverse → 𝖑,toFinset_cons → 𝖙,nodup_reverse → 𝖚,pairwise_map → 𝖟,toFinset_card_le → Ŀ,sum_reverse → ŀ,map_cons → Ł,head_eq_getElem_zero → ł,getLast_eq_getElem → Ń,foldr_cons → ń
open List.Nodup renaming getElem_inj_iff → 𝓽
open List.Pairwise renaming nil → 𝕔
open Nat renaming mul_le_mul_right → 𝒥,mul_le_mul_left → 𝒨,le_of_mul_le_mul_right → 𝓒,zero_le → 𝔇,pos_of_ne_zero → 𝔚,mul_le_mul → 𝔱,factorial_pos → 𝔲,pow_le_pow_right → 𝔿,choose_succ_right_eq → 𝕌,minFac_prime → 𝕏,add_le_add → 𝕚,pow_le_pow_left → 𝕠,floor → 𝕭,le_mul_self → 𝕵,sub_le → 𝕷,sub_lt_left_of_lt_add → 𝕾,sub_zero → 𝖉,le_floor → 𝖊,sub_one_lt_floor → 𝖒,div_le_div_right → 𝖓,choose_one_right → 𝖔,add_le_add_right → 𝖕,factorial_succ → 𝖞,lt_of_not_le → ą,le_of_not_lt → Ć,div_add_mod → ć,mul_div_le → Ĉ,succ_mul → ċ,floor_le → Č,cast_sub → č,Coprime → Ď,mod_lt → ď
open Real renaming exp → 𝒪,exp_nat_mul → 𝔄,log → 𝔍,exp_pos → 𝔔,rpow → 𝔨,exp_add → 𝔬,sqrt → 𝕇,add_one_le_exp → 𝕛,rpow_natCast → 𝕦,exp_lt_exp → 𝕱,rpow_mul → 𝕻,exp_one_lt_d9 → 𝖘,exp_le_exp → Ą,le_sqrt → ĉ,sqrt_le_left → ķ,sq_sqrt → ĸ,rpow_nonneg → Ĺ,rpow_lt_rpow → ĺ,one_le_exp → Ļ,log_nonneg → ļ,exp_one_gt_d9 → Ľ,exp_log → ľ
open Set renaming InjOn → 𝔪,PairwiseDisjoint → 𝔾
open ZMod renaming val_lt → 𝖎,val_intCast → Ĵ,unitOfCoprime → ĵ,intCast_zmod_eq_zero_iff_dvd → Ķ


namespace Arxiv2602Proof

open Finset
open scoped BigOperators
open OMA.S_arxiv_2602_19989

def IsDissociated {G : Type*} [AddCommGroup G] (D : Finset G) : Prop :=
  ∀ f : G → ℤ, (∀ x ∈ D, f x = -1 ∨ f x = 0 ∨ f x = 1) →
    (∑ x ∈ D, f x • x) = 0 → ∀ x ∈ D, f x = 0

lemma isDissociated_empty {G : Type*} [AddCommGroup G] : IsDissociated (∅ : Finset G) := by
  intro _ _ _ x hx; exact (𝓣 x hx).elim

lemma IsDissociated.subset {G : Type*} [AddCommGroup G] {D₁ D₂ : Finset G}
    (hD₂ : IsDissociated D₂) (hsub : D₁ ⊆ D₂) : IsDissociated D₁ := by
  classical
  intro f hf hsum x hx
  let g : G → ℤ := fun y => if y ∈ D₁ then f y else 0
  have hg : ∀ y ∈ D₂, g y = -1 ∨ g y = 0 ∨ g y = 1 := by
    intro y _; dsimp only [g]; split_ifs with hy
    · exact hf y hy
    · exact Or.inr (Or.inl rfl)
  have hgsum : ∑ y ∈ D₂, g y • y = 0 := by
    have : ∑ y ∈ D₂, g y • y = ∑ y ∈ D₁, f y • y := by
      rw [← 𝓴 hsub]
      · refine 𝒼 rfl fun y hy => by simp [g, hy]
      · intro y _ hy; simp [g, hy]
    rw [this, hsum]
  have := hD₂ g hg hgsum x (hsub hx)
  simpa [g, hx] using this

lemma IsDissociated.zero_notMem {G : Type*} [AddCommGroup G] {D : Finset G}
    (hD : IsDissociated D) : (0 : G) ∉ D := by
  classical
  intro h0
  let f : G → ℤ := fun y => if y = 0 then 1 else 0
  have hf : ∀ y ∈ D, f y = -1 ∨ f y = 0 ∨ f y = 1 := by
    intro y _; dsimp only [f]; split_ifs <;> simp
  have hsum : ∑ y ∈ D, f y • y = 0 := by
    apply 𝕅; intro y _; dsimp only [f]; split_ifs with hy <;> simp [hy]
  have := hD f hf hsum 0 h0
  simp [f] at this

lemma IsDissociated.subsetSum_inj {G : Type*} [AddCommGroup G] {D : Finset G}
    (hD : IsDissociated D) :
    𝔪 (fun S : Finset G => ∑ x ∈ S, x) (D.powerset : Set (Finset G)) := by
  classical
  intro S₁ hS₁ S₂ hS₂ heq
  rw [𝒳, 𝓆] at hS₁ hS₂
  let f : G → ℤ := fun x => (if x ∈ S₁ then 1 else 0) - (if x ∈ S₂ then 1 else 0)
  have hf : ∀ x ∈ D, f x = -1 ∨ f x = 0 ∨ f x = 1 := by
    intro x _; dsimp only [f]; split_ifs <;> decide
  have hsum : ∑ x ∈ D, f x • x = 0 := by
    have h1 : ∑ x ∈ D, (if x ∈ S₁ then (1 : ℤ) else 0) • x = ∑ x ∈ S₁, x := by
      rw [← 𝓴 hS₁]
      · refine 𝒼 rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    have h2 : ∑ x ∈ D, (if x ∈ S₂ then (1 : ℤ) else 0) • x = ∑ x ∈ S₂, x := by
      rw [← 𝓴 hS₂]
      · refine 𝒼 rfl fun x hx => by simp [hx]
      · intro x _ hx; simp [hx]
    calc ∑ x ∈ D, f x • x
        = ∑ x ∈ D, ((if x ∈ S₁ then (1 : ℤ) else 0) • x - (if x ∈ S₂ then (1 : ℤ) else 0) • x) := by
            refine 𝒼 rfl fun x _ => ?_; dsimp only [f]; rw [sub_zsmul]; abel
      _ = (∑ x ∈ D, (if x ∈ S₁ then (1 : ℤ) else 0) • x) -
          (∑ x ∈ D, (if x ∈ S₂ then (1 : ℤ) else 0) • x) := ė _ _
      _ = (∑ x ∈ S₁, x) - (∑ x ∈ S₂, x) := by rw [h1, h2]
      _ = 0 := sub_eq_zero.mpr heq
  ext x
  by_cases hxD : x ∈ D
  · have hfx := hD f hf hsum x hxD
    dsimp only [f] at hfx
    by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp_all
  · exact ⟨fun h => (hxD (hS₁ h)).elim, fun h => (hxD (hS₂ h)).elim⟩

lemma IsDissociated.sum_ne_zero {G : Type*} [AddCommGroup G] {D S : Finset G}
    (hD : IsDissociated D) (hS : S ⊆ D) (hne : S.Nonempty) : ∑ x ∈ S, x ≠ 0 := by
  intro h0
  have heq := hD.subsetSum_inj (𝒳.mpr (𝓆.mpr hS))
    (𝒳.mpr (𝓆.mpr (𝔢 D))) (by simpa using h0)
  exact hne.ne_empty heq

lemma IsDissociated.smul_unit {k : ℕ} {D : Finset (ZMod k)} (hD : IsDissociated D)
    {u : (ZMod k)ˣ} : IsDissociated (D.image fun x => (u : ZMod k) * x) := by
  classical
  have hinj : 𝓀 (fun x : ZMod k => (u : ZMod k) * x) :=
    u.mulLeft.injective
  intro f hf hsum y hy
  rcases 𝒠.mp hy with ⟨x, hx, rfl⟩
  rw [𝓑 (fun a _ b _ hab => hinj hab)] at hsum
  have hmul : (u : ZMod k) * (∑ d ∈ D, f ((u : ZMod k) * d) • d) = 0 := by
    rw [𝔘]
    convert hsum using 1
    refine 𝒼 rfl fun d _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  have hsum0 : ∑ d ∈ D, f ((u : ZMod k) * d) • d = 0 := by
    have := congrArg (fun z => ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * z) hmul
    simpa [← mul_assoc] using this
  exact hD (fun d => f ((u : ZMod k) * d)) (fun d hd => hf _ (𝒰 _ hd)) hsum0 x hx

def InSpan {G : Type*} [AddCommGroup G] (D : Finset G) (x : G) : Prop :=
  ∃ f : G → ℤ, (∀ d ∈ D, f d = -1 ∨ f d = 0 ∨ f d = 1) ∧ x = ∑ d ∈ D, f d • d

lemma mem_inSpan_of_mem {G : Type*} [AddCommGroup G] {D : Finset G} {x : G} (hx : x ∈ D) :
    InSpan D x := by
  classical
  refine ⟨fun d => if d = x then 1 else 0, fun d _ => by dsimp only; split_ifs <;> simp, ?_⟩
  simp [hx]

lemma inSpan_of_not_isDissociated_insert {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} {x : G} (hD : IsDissociated D) (hx : x ∉ D)
    (hnot : ¬ IsDissociated (insert x D)) : InSpan D x := by
  unfold IsDissociated at hnot
  push Not at hnot
  obtain ⟨f, hf, hsum, y, hy, hfy⟩ := hnot
  have hfx : f x ≠ 0 := by
    intro hfx0
    rw [𝓵 hx, hfx0, zero_zsmul, zero_add] at hsum
    have hyD : y ∈ D := by
      rcases 𝒵.mp hy with rfl | hyD
      · exact (hfy hfx0).elim
      · exact hyD
    exact hfy (hD f (fun d hd => hf d (𝓎 hd)) hsum y hyD)
  have hfx1 : f x = -1 ∨ f x = 1 := by
    rcases hf x (𝔫 x D) with h | h | h
    · exact Or.inl h
    · exact (hfx h).elim
    · exact Or.inr h
  rw [𝓵 hx] at hsum
  rcases hfx1 with h1 | h1
  · refine ⟨fun d => f d, fun d hd => hf d (𝓎 hd), ?_⟩
    rw [h1, neg_one_zsmul] at hsum
    calc x = x + (-x + ∑ d ∈ D, f d • d) := by rw [hsum, add_zero]
      _ = ∑ d ∈ D, f d • d := by abel
  · refine ⟨fun d => -f d, fun d hd => ?_, ?_⟩
    · rcases hf d (𝓎 hd) with h | h | h <;> simp [h]
    · rw [h1, one_zsmul] at hsum
      have hneg : x = -(∑ d ∈ D, f d • d) := eq_neg_of_add_eq_zero_left hsum
      rw [hneg, ← 𝔈]
      refine 𝒼 rfl fun d _ => by rw [neg_zsmul]

lemma exists_maximal_dissociated {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) :
    ∃ D ⊆ B, IsDissociated D ∧ ∀ b ∈ B, InSpan D b := by
  classical
  let F := B.powerset.filter IsDissociated
  have hFne : F.Nonempty := ⟨∅, by simp [F, isDissociated_empty]⟩
  obtain ⟨D, hDF, hmax⟩ := ĩ F Ĳ hFne
  rw [𝒜, 𝓆] at hDF
  refine ⟨D, hDF.1, hDF.2, fun b hb => ?_⟩
  by_cases hbD : b ∈ D
  · exact mem_inSpan_of_mem hbD
  · refine inSpan_of_not_isDissociated_insert hDF.2 hbD fun hins => ?_
    have hmem : insert b D ∈ F := by
      rw [𝒜, 𝓆]
      exact ⟨ħ hb hDF.1, hins⟩
    have hle := hmax (insert b D) hmem
    rw [𝕬 hbD] at hle
    omega

lemma dissociated_absorb_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D₁ D₂ : Finset G} (hdisj : Disjoint D₁ D₂) (hD : IsDissociated (D₁ ∪ D₂))
    {x : G} (hx0 : x ≠ 0) :
    IsDissociated (insert x D₁) ∨ IsDissociated (insert x D₂) := by
  by_contra hboth
  push Not at hboth
  have hD₁ : IsDissociated D₁ := hD.subset 𝒻
  have hD₂ : IsDissociated D₂ := hD.subset 𝓔
  have hx1 : x ∉ D₁ := fun hx => hboth.1 (by simpa [𝕺 hx] using hD₁)
  have hx2 : x ∉ D₂ := fun hx => hboth.2 (by simpa [𝕺 hx] using hD₂)
  obtain ⟨f₁, hf₁, hsum₁⟩ := inSpan_of_not_isDissociated_insert hD₁ hx1 hboth.1
  obtain ⟨f₂, hf₂, hsum₂⟩ := inSpan_of_not_isDissociated_insert hD₂ hx2 hboth.2
  let f : G → ℤ := fun d => if d ∈ D₁ then f₁ d else -f₂ d
  have hf : ∀ d ∈ D₁ ∪ D₂, f d = -1 ∨ f d = 0 ∨ f d = 1 := by
    intro d hd
    dsimp only [f]
    split_ifs with h1
    · exact hf₁ d h1
    · have h2 : d ∈ D₂ := (𝒸.mp hd).resolve_left h1
      rcases hf₂ d h2 with h | h | h <;> simp [h]
  have hsum : ∑ d ∈ D₁ ∪ D₂, f d • d = 0 := by
    rw [𝓖 hdisj]
    have hs1 : ∑ d ∈ D₁, f d • d = ∑ d ∈ D₁, f₁ d • d := 𝒼 rfl fun d hd => by simp [f, hd]
    have hs2 : ∑ d ∈ D₂, f d • d = -(∑ d ∈ D₂, f₂ d • d) := by
      rw [← 𝔈]
      refine 𝒼 rfl fun d hd => ?_
      have hd1 : d ∉ D₁ := 𝖆.mp hdisj hd
      simp [f, hd1]
    rw [hs1, hs2, ← hsum₁, ← hsum₂, add_neg_cancel]
  have hall0 := hD f hf hsum
  apply hx0
  rw [hsum₁]
  apply 𝕅
  intro d hd
  have := hall0 d (𝒩 D₂ hd)
  simp [f, hd] at this
  simp [this]

def centerInt (k : ℕ) (x : ZMod k) : ℤ :=
  if 2 * x.val ≤ k then (x.val : ℤ) else (x.val : ℤ) - (k : ℤ)

lemma centerInt_cast (k : ℕ) [NeZero k] (x : ZMod k) : ((centerInt k x : ℤ) : ZMod k) = x := by
  unfold centerInt
  split_ifs <;> simp

lemma centerInt_bounds (k : ℕ) [NeZero k] (x : ZMod k) :
    -(k : ℤ) < 2 * centerInt k x ∧ 2 * centerInt k x ≤ (k : ℤ) := by
  unfold centerInt
  have hlt : x.val < k := x.val_lt
  split_ifs with h <;> omega

lemma centerInt_of_int {k : ℕ} [NeZero k] {a : ℤ} (h1 : -(k : ℤ) < 2 * a) (h2 : 2 * a ≤ (k : ℤ)) :
    centerInt k (a : ZMod k) = a := by
  have hcast : ((centerInt k (a : ZMod k) - a : ℤ) : ZMod k) = 0 := by
    simp [centerInt_cast]
  rw [Ķ] at hcast
  obtain ⟨q, hq⟩ := hcast
  have hb := centerInt_bounds k (a : ZMod k)
  have hdiff : -(2 * (k : ℤ)) < 2 * (centerInt k (a : ZMod k) - a) ∧
      2 * (centerInt k (a : ZMod k) - a) < 2 * (k : ℤ) := by omega
  rw [hq] at hdiff
  have hkpos : (0 : ℤ) < k := Int.natCast_pos.mpr (NeZero.pos k)
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

lemma centerInt_ne_zero {k : ℕ} [NeZero k] {x : ZMod k} (hx : x ≠ 0) : centerInt k x ≠ 0 := by
  intro h0
  apply hx
  rw [← centerInt_cast k x, h0, Ċ]

lemma centerInt_neg_eq {k : ℕ} [NeZero k] {x : ZMod k} (hlt : 2 * |centerInt k x| < (k : ℤ)) :
    centerInt k (-x) = -centerInt k x := by
  have hx : (-x : ZMod k) = ((-centerInt k x : ℤ) : ZMod k) := by
    simp [centerInt_cast]
  rw [hx]
  apply centerInt_of_int
  · have := neg_abs_le (centerInt k x); have := le_abs_self (centerInt k x); omega
  · have := neg_abs_le (centerInt k x); have := le_abs_self (centerInt k x); omega

lemma rectify_of_max_dissociated {k : ℕ} (hk : 2 ≤ k) {B D : Finset (ZMod k)}
    (hD_span : ∀ b ∈ B, InSpan D b) {M : ℕ} (hM_pos : 0 < M)
    (hM_pow : M ^ D.card < k.minFac) (h2h : 2 * D.card < M) :
    ∃ u : (ZMod k)ˣ, ∀ b ∈ B, |centerInt k ((u : ZMod k) * b)| * (M : ℤ) ≤ (D.card : ℤ) * (k : ℤ) := by
  have : NeZero k := ⟨by omega⟩
  let p := k.minFac
  have hp_prime : p.Prime := 𝕏 (by omega)
  let box : Fin p → (D → Fin M) := fun l d =>
    ⟨(M * (((l.val : ZMod k) * d.val).val)) / k, by
      have hlt : (((l.val : ZMod k) * d.val).val) < k := 𝖎 _
      exact Nat.div_lt_of_lt_mul (by nlinarith)⟩
  have hcard_lt : 𝒡 (D → Fin M) < 𝒡 (Fin p) := by
    simp only [Ĕ, 𝓉, 𝔉]
    exact hM_pow
  obtain ⟨l₁, l₂, hne, hbox⟩ := Ē box hcard_lt
  have hex : ∃ a b : Fin p, a.val < b.val ∧ box a = box b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨l₁, l₂, h, hbox⟩
    · exact ⟨l₂, l₁, h, hbox.symm⟩
  obtain ⟨a, b, hab, hbox_ab⟩ := hex
  let lam : ℕ := b.val - a.val
  have hlam_pos : 0 < lam := by omega
  have hlam_lt : lam < p := by have := b.isLt; omega
  have hcop : Ď lam k := by
    by_contra hnc
    have hg1 : 1 < Nat.gcd lam k := by
      have hgpos : 0 < Nat.gcd lam k := Nat.gcd_pos_of_pos_left k hlam_pos
      unfold Ď at hnc; omega
    let q := (Nat.gcd lam k).minFac
    have hq_prime : q.Prime := 𝕏 (by omega)
    have hq_dvd_g : q ∣ Nat.gcd lam k := Nat.minFac_dvd _
    have hq_dvd_k : q ∣ k := dvd_trans hq_dvd_g (Nat.gcd_dvd_right lam k)
    have hq_dvd_lam : q ∣ lam := dvd_trans hq_dvd_g (Nat.gcd_dvd_left lam k)
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_k
    have hq_le_lam : q ≤ lam := Nat.le_of_dvd hlam_pos hq_dvd_lam
    omega
  let u : (ZMod k)ˣ := ĵ lam hcop
  have hu_val : (u : ZMod k) = (b.val : ZMod k) - (a.val : ZMod k) := by
    change (lam : ZMod k) = (b.val : ZMod k) - (a.val : ZMod k)
    simp only [lam, č (le_of_lt hab)]
  have hd_bound : ∀ d ∈ D, |centerInt k ((u : ZMod k) * d)| * (M : ℤ) < (k : ℤ) := by
    intro d hd
    have heq_q : (M * (((a.val : ZMod k) * d).val)) / k = (M * (((b.val : ZMod k) * d).val)) / k := by
      have := congrFun hbox_ab ⟨d, hd⟩
      exact congrArg Fin.val this
    let xa : ℕ := ((a.val : ZMod k) * d).val
    let xb : ℕ := ((b.val : ZMod k) * d).val
    have hxa_lt : xa < k := 𝖎 _
    have hxb_lt : xb < k := 𝖎 _
    have hdiff_nat : |(xb : ℤ) - (xa : ℤ)| * (M : ℤ) < (k : ℤ) := by
      have ha1 := ć (M * xa) k
      have hb1 := ć (M * xb) k
      have ha2 : (M * xa) % k < k := ď _ (by omega)
      have hb2 : (M * xb) % k < k := ď _ (by omega)
      have heq_z : ((M * xa / k : ℕ) : ℤ) = ((M * xb / k : ℕ) : ℤ) := by exact_mod_cast heq_q
      have ha1z : (k : ℤ) * ((M * xa / k : ℕ) : ℤ) + ((M * xa % k : ℕ) : ℤ) = (M : ℤ) * (xa : ℤ) := by
        exact_mod_cast ha1
      have hb1z : (k : ℤ) * ((M * xb / k : ℕ) : ℤ) + ((M * xb % k : ℕ) : ℤ) = (M : ℤ) * (xb : ℤ) := by
        exact_mod_cast hb1
      have hdiff : ((xb : ℤ) - (xa : ℤ)) * (M : ℤ) =
          ((M * xb % k : ℕ) : ℤ) - ((M * xa % k : ℕ) : ℤ) := by
        rw [heq_z] at ha1z; linarith
      have hlt_abs : |((xb : ℤ) - (xa : ℤ)) * (M : ℤ)| < (k : ℤ) := by
        rw [hdiff, abs_lt]
        have : (0 : ℤ) ≤ ((M * xa % k : ℕ) : ℤ) := 𝔩 _
        have : (0 : ℤ) ≤ ((M * xb % k : ℕ) : ℤ) := 𝔩 _
        have : ((M * xa % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast ha2
        have : ((M * xb % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast hb2
        constructor <;> linarith
      simpa [abs_mul, abs_of_pos (show (0 : ℤ) < M by exact_mod_cast hM_pos)] using hlt_abs
    have hcast_u : ((u : ZMod k) * d) = (((xb : ℤ) - (xa : ℤ) : ℤ) : ZMod k) := by
      rw [hu_val, sub_mul]
      simp [xa, xb]
    have hcenter_eq : centerInt k ((u : ZMod k) * d) = (xb : ℤ) - (xa : ℤ) := by
      rw [hcast_u]
      apply centerInt_of_int
      · have hM2 : (2 : ℤ) ≤ M := by
          by_cases hD0 : D.card = 0
          · exfalso; exact 𝓣 d (𝓳.mp hD0 ▸ hd)
          · omega
        have h1 := neg_abs_le ((xb : ℤ) - (xa : ℤ))
        have h2 := le_abs_self ((xb : ℤ) - (xa : ℤ))
        nlinarith
      · have hM2 : (2 : ℤ) ≤ M := by
          by_cases hD0 : D.card = 0
          · exfalso; exact 𝓣 d (𝓳.mp hD0 ▸ hd)
          · omega
        have h2 := le_abs_self ((xb : ℤ) - (xa : ℤ))
        nlinarith
    rw [hcenter_eq]
    exact hdiff_nat
  refine ⟨u, fun b hb => ?_⟩
  obtain ⟨f, hf, hbf⟩ := hD_span b hb
  let s : ℤ := ∑ d ∈ D, f d * centerInt k ((u : ZMod k) * d)
  have hs_abs : |s| * (M : ℤ) ≤ (D.card : ℤ) * (k : ℤ) := by
    have h1 : |s| ≤ ∑ d ∈ D, |f d * centerInt k ((u : ZMod k) * d)| := 𝔀 _ _
    have hMnn : (0 : ℤ) ≤ M := 𝔩 M
    calc |s| * (M : ℤ)
        ≤ (∑ d ∈ D, |f d * centerInt k ((u : ZMod k) * d)|) * (M : ℤ) :=
          mul_le_mul_of_nonneg_right h1 hMnn
      _ = ∑ d ∈ D, |f d * centerInt k ((u : ZMod k) * d)| * (M : ℤ) := 𝓜 _ _ _
      _ ≤ ∑ _d ∈ D, (k : ℤ) := by
          refine 𝒺 fun d hd => ?_
          have hfd : |f d| ≤ 1 := by rcases hf d hd with h | h | h <;> simp [h]
          rw [abs_mul]
          calc |f d| * |centerInt k ((u : ZMod k) * d)| * (M : ℤ)
              ≤ 1 * |centerInt k ((u : ZMod k) * d)| * (M : ℤ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfd (abs_nonneg _)) hMnn
            _ ≤ (k : ℤ) := by linarith [hd_bound d hd]
      _ = (D.card : ℤ) * (k : ℤ) := by simp
  have hs_cast : (s : ZMod k) = (u : ZMod k) * b := by
    rw [hbf, 𝔘]
    simp only [s, 𝕧, Int.cast_mul, centerInt_cast]
    refine 𝒼 rfl fun d _ => ?_
    rw [zsmul_eq_mul]; ring
  have hs_center : centerInt k ((u : ZMod k) * b) = s := by
    rw [← hs_cast]
    apply centerInt_of_int
    · have h1 := neg_abs_le s
      have h2 := le_abs_self s
      have h2hz : 2 * (D.card : ℤ) < (M : ℤ) := by exact_mod_cast h2h
      have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
      nlinarith
    · have h2 := le_abs_self s
      have h2hz : 2 * (D.card : ℤ) < (M : ℤ) := by exact_mod_cast h2h
      have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
      nlinarith
  rw [hs_center]
  exact hs_abs



lemma card_restricted_sumset_ge (P : Finset ℤ) (hP : 2 ≤ P.card) :
    2 * P.card - 3 ≤ (P.offDiag.image fun p : ℤ × ℤ => p.1 + p.2).card := by
  let l := P.sort (· ≤ ·)
  let r := P.card
  have hlen : l.length = r := 𝓹 _
  have hnd : l.Nodup := 𝕉 P (· ≤ ·)
  have hpw : l.Pairwise (· ≤ ·) := 𝔶 P (· ≤ ·)
  have hlt : ∀ i j : ℕ, (hi : i < r) → (hj : j < r) → i < j →
      l[i]'(by omega) < l[j]'(by omega) := by
    intro i j hi hj hij
    have hle := 𝔒.mp hpw i j (by omega) (by omega) hij
    have hne : l[i]'(by omega) ≠ l[j]'(by omega) := fun e =>
      (by omega : i ≠ j) ((𝓽 hnd).mp e)
    omega
  have hmemP : ∀ i : ℕ, (hi : i < r) → l[i]'(by omega) ∈ P := fun i hi =>
    (𝔥 (· ≤ ·)).mp (𝒽 _)
  let f : Fin (2 * r - 3) → ℤ := fun t =>
    if ht : t.val < r - 1 then l[0]'(by omega) + l[t.val + 1]'(by omega)
    else l[t.val - (r - 2)]'(by omega) + l[r - 1]'(by omega)
  have hf_mem : ∀ t : Fin (2 * r - 3), f t ∈ P.offDiag.image fun p : ℤ × ℤ => p.1 + p.2 := by
    intro t
    dsimp only [f]
    split_ifs with ht
    · refine 𝒠.mpr ⟨(l[0]'(by omega), l[t.val + 1]'(by omega)), ?_, rfl⟩
      rw [𝕟]
      refine ⟨hmemP 0 (by omega), hmemP (t.val + 1) (by omega), ?_⟩
      exact ne_of_lt (hlt 0 (t.val + 1) (by omega) (by omega) (by omega))
    · refine 𝒠.mpr ⟨(l[t.val - (r - 2)]'(by omega), l[r - 1]'(by omega)), ?_, rfl⟩
      rw [𝕟]
      refine ⟨hmemP (t.val - (r - 2)) (by omega), hmemP (r - 1) (by omega), ?_⟩
      exact ne_of_lt (hlt (t.val - (r - 2)) (r - 1) (by omega) (by omega) (by omega))
  have hf_mono : StrictMono f := by
    intro a b hab
    have hv : a.val < b.val := hab
    dsimp only [f]
    split_ifs with ha hb hb
    · have := hlt (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega); omega
    · have h1 : l[a.val + 1]'(by omega) ≤ l[r - 1]'(by omega) := by
        by_cases heq : a.val + 1 = r - 1
        · simp [heq]
        · exact le_of_lt (hlt (a.val + 1) (r - 1) (by omega) (by omega) (by omega))
      have h2 := hlt 0 (b.val - (r - 2)) (by omega) (by omega) (by omega)
      omega
    · omega
    · have := hlt (a.val - (r - 2)) (b.val - (r - 2)) (by omega) (by omega) (by omega); omega
  have hle := 𝒯 (s := (𝒝 : Finset (Fin (2 * r - 3)))) f
    (fun t _ => hf_mem t) (fun a _ b _ e => hf_mono.injective e)
  simpa using hle

lemma split_finset_card {α : Type*} [DecidableEq α] (S : Finset α) {a : ℕ} (ha : a ≤ S.card) :
    ∃ S₁ S₂ : Finset α, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ S₁.card = a ∧ S₂.card = S.card - a := by
  obtain ⟨S₁, hsub, hcard⟩ := 𝔺 ha
  refine ⟨S₁, S \ S₁, Ĭ, 𝕫 hsub, hcard, ?_⟩
  rw [𝓬, 𝓥.mpr hsub, hcard]

def listUnion {α : Type*} [DecidableEq α] (L : List (Finset α)) : Finset α :=
  L.foldr (· ∪ ·) ∅

lemma mem_listUnion {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ listUnion L ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp [listUnion]
  | cons B Bs ih =>
    simp only [listUnion, ń, 𝒸, 𝓄, exists_eq_or_imp]
    exact or_congr_right ih

lemma listUnion_nil {α : Type*} [DecidableEq α] : listUnion ([] : List (Finset α)) = ∅ := rfl

lemma listUnion_singleton {α : Type*} [DecidableEq α] (B : Finset α) : listUnion [B] = B := 𝕜 B

lemma listUnion_append {α : Type*} [DecidableEq α] (L₁ L₂ : List (Finset α)) :
    listUnion (L₁ ++ L₂) = listUnion L₁ ∪ listUnion L₂ := by
  ext x; simp [mem_listUnion, or_and_right, exists_or]

lemma listUnion_cons {α : Type*} [DecidableEq α] (B : Finset α) (L : List (Finset α)) :
    listUnion (B :: L) = B ∪ listUnion L := rfl

lemma subset_listUnion {α : Type*} [DecidableEq α] {B : Finset α} {L : List (Finset α)}
    (hB : B ∈ L) : B ⊆ listUnion L := fun _ hx => mem_listUnion.mpr ⟨B, hB, hx⟩

lemma disjoint_listUnion_right {α : Type*} [DecidableEq α] {S : Finset α} {L : List (Finset α)} :
    Disjoint S (listUnion L) ↔ ∀ B ∈ L, Disjoint S B := by
  simp only [𝒢, mem_listUnion]
  constructor
  · intro h B hB x hx hxB; exact h hx ⟨B, hB, hxB⟩
  · rintro h x hx ⟨B, hB, hxB⟩; exact h B hB hx hxB

lemma sum_listUnion {α G : Type*} [DecidableEq α] [AddCommMonoid G] (f : α → G) :
    ∀ L : List (Finset α), L.Pairwise Disjoint →
      ∑ x ∈ listUnion L, f x = (L.map fun B => ∑ x ∈ B, f x).sum := by
  intro L hpw
  induction L with
  | nil => simp [listUnion]
  | cons B Bs ih =>
    rw [𝒭] at hpw
    rw [listUnion_cons, 𝓖 (disjoint_listUnion_right.mpr hpw.1), Ł, 𝔜, ih hpw.2]

lemma partition_into_equal_parts {α : Type*} [DecidableEq α] :
    ∀ (n d : ℕ) (S : Finset α), S.card = n * d →
      ∃ parts : List (Finset α),
        parts.length = n ∧ parts.Pairwise Disjoint ∧
        (∀ Q ∈ parts, Q.card = d) ∧ listUnion parts = S := by
  intro n
  induction n with
  | zero =>
    intro d S hS
    have hSe : S = ∅ := 𝓳.mp (by simpa using hS)
    exact ⟨[], rfl, 𝕔, fun _ h => (𝕍 h).elim, by simp [listUnion, hSe]⟩
  | succ n ih =>
    intro d S hS
    have hd_le : d ≤ S.card := by rw [hS, ċ]; omega
    obtain ⟨Q, R, hdisj, hun, hQcard, hRcard⟩ := split_finset_card S hd_le
    have hRc : R.card = n * d := by rw [hRcard, hS, ċ]; omega
    obtain ⟨parts, hlen, hpw, hcards, hlu⟩ := ih d R hRc
    refine ⟨Q :: parts, by simp [hlen], ?_, ?_, ?_⟩
    · rw [𝒭]
      refine ⟨fun B hB => ?_, hpw⟩
      have hsub : B ⊆ R := hlu ▸ subset_listUnion hB
      exact 𝓋 hsub hdisj
    · intro B hB
      rcases 𝓄.mp hB with rfl | hB'
      · exact hQcard
      · exact hcards B hB'
    · rw [listUnion_cons, hlu, hun]

lemma absorb_list {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ (xs : List G) (parts : List (Finset G)),
      xs.Nodup → (∀ x ∈ xs, x ≠ 0) → (∀ x ∈ xs, x ∉ listUnion parts) →
      xs.length + 1 ≤ parts.length →
      parts.Pairwise Disjoint → IsDissociated (listUnion parts) →
      ∃ (used unused : List (Finset G)),
        used.length = xs.length ∧
        unused.length = parts.length - xs.length ∧
        (used ++ unused).Pairwise Disjoint ∧
        (∀ B ∈ used, IsDissociated B ∧ ∃ Q ∈ parts, ∃ x ∈ xs, B = insert x Q) ∧
        (∀ Q ∈ unused, Q ∈ parts) ∧
        IsDissociated (listUnion unused) ∧
        listUnion (used ++ unused) = xs.toFinset ∪ listUnion parts := by
  intro xs
  induction xs with
  | nil =>
    intro parts _ _ _ _ hpw hD
    refine ⟨[], parts, rfl, by simp, hpw, fun _ h => (𝕍 h).elim,
      fun _ h => h, hD, by simp⟩
  | cons x xs' ih =>
    intro parts hnd hne0 hnotmem hlen hpw hD
    rw [𝔦] at hnd
    have hlen' : xs'.length + 1 ≤ parts.length := by simp at hlen; omega
    obtain ⟨used', unused', hulen', hunlen', hpw', hused', hunused', hD', hlu'⟩ :=
      ih parts hnd.2 (fun y hy => hne0 y (by simp [hy]))
        (fun y hy => hnotmem y (by simp [hy])) hlen' hpw hD
    have hun_ge2 : 2 ≤ unused'.length := by simp at hlen; omega
    cases hun_eq : unused' with
    | nil => simp [hun_eq] at hun_ge2
    | cons Q₁ tail1 =>
      cases htail : tail1 with
      | nil => simp [hun_eq, htail] at hun_ge2
      | cons Q₂ rest =>
        rw [hun_eq, htail] at hunlen' hpw' hunused' hD' hlu'
        have hpw_un : (Q₁ :: Q₂ :: rest).Pairwise Disjoint :=
          (𝓚.mp hpw').2.1
        have hQ12_disj : Disjoint Q₁ Q₂ := (𝒭.mp hpw_un).1 Q₂ (by simp)
        have hQ12_diss : IsDissociated (Q₁ ∪ Q₂) :=
          hD'.subset (𝕙 (subset_listUnion (by simp)) (subset_listUnion (by simp)))
        have hx0 : x ≠ 0 := hne0 x (by simp)
        have hx_not_lu : x ∉ listUnion (used' ++ Q₁ :: Q₂ :: rest) := by
          rw [hlu']
          intro hm
          rcases 𝒸.mp hm with hm1 | hm2
          · exact hnd.1 (𝒬.mp hm1)
          · exact hnotmem x (by simp) hm2
        have hx_not_B : ∀ B ∈ used' ++ Q₁ :: Q₂ :: rest, x ∉ B := fun B hB hxm =>
          hx_not_lu (mem_listUnion.mpr ⟨B, hB, hxm⟩)
        rcases dissociated_absorb_one hQ12_disj hQ12_diss hx0 with h1 | h2
        ·
          refine ⟨insert x Q₁ :: used', Q₂ :: rest, by simp [hulen'], by simp at hunlen' ⊢; omega, ?_, ?_, ?_, ?_, ?_⟩
          ·
            rw [𝓱, 𝒭]
            have hpw_drop : (used' ++ Q₂ :: rest).Pairwise Disjoint := by
              rw [𝓚] at hpw' ⊢
              refine ⟨hpw'.1, (𝒭.mp hpw'.2.1).2, fun a ha b hb =>
                hpw'.2.2 a ha b (by simp [hb])⟩
            refine ⟨fun B hB => ?_, hpw_drop⟩
            have hQ1_disj_B : Disjoint Q₁ B := by
              rcases 𝓙.mp hB with hBu | hBr
              · exact ((𝓚.mp hpw').2.2 B hBu Q₁ (by simp)).symm
              · exact (𝒭.mp hpw_un).1 B (by simp [hBr])
            rw [𝕯]
            exact ⟨hx_not_B B (by rcases 𝓙.mp hB with h | h <;> simp [h]), hQ1_disj_B⟩
          · intro B hB
            rcases 𝓄.mp hB with rfl | hBu
            · exact ⟨h1, Q₁, hunused' Q₁ (by simp), x, by simp, rfl⟩
            · obtain ⟨hd, Q, hQp, y, hy, rfl⟩ := hused' B hBu
              exact ⟨hd, Q, hQp, y, by simp [hy], rfl⟩
          · intro Q hQ; exact hunused' Q (by simp [hQ])
          · exact hD'.subset fun z hz => by
              rw [mem_listUnion] at hz ⊢
              rcases hz with ⟨B, hB, hzB⟩
              exact ⟨B, by simp [hB], hzB⟩
          · rw [𝓱, listUnion_cons, listUnion_append, listUnion_cons, 𝖙]
            rw [𝕁, 𝕁]
            congr 1
            have h1 : Q₁ ∪ (listUnion used' ∪ (Q₂ ∪ listUnion rest)) = listUnion (used' ++ Q₁ :: Q₂ :: rest) := by
              rw [listUnion_append, listUnion_cons, listUnion_cons]; ac_rfl
            rw [h1, hlu']
        ·
          refine ⟨insert x Q₂ :: used', Q₁ :: rest, by simp [hulen'], by simp at hunlen' ⊢; omega, ?_, ?_, ?_, ?_, ?_⟩
          · rw [𝓱, 𝒭]
            have hpw_drop : (used' ++ Q₁ :: rest).Pairwise Disjoint := by
              rw [𝓚] at hpw' ⊢
              have hpw_q1r : (Q₁ :: rest).Pairwise Disjoint := by
                rw [𝒭] at hpw_un ⊢
                exact ⟨fun B hB => hpw_un.1 B (by simp [hB]), (𝒭.mp hpw_un.2).2⟩
              refine ⟨hpw'.1, hpw_q1r, fun a ha b hb => hpw'.2.2 a ha b ?_⟩
              rcases 𝓄.mp hb with rfl | hb'
              · simp
              · simp [hb']
            refine ⟨fun B hB => ?_, hpw_drop⟩
            have hQ2_disj_B : Disjoint Q₂ B := by
              rcases 𝓙.mp hB with hBu | hBr
              · exact ((𝓚.mp hpw').2.2 B hBu Q₂ (by simp)).symm
              · rcases 𝓄.mp hBr with rfl | hBrest
                · exact hQ12_disj.symm
                · exact (𝒭.mp (𝒭.mp hpw_un).2).1 B hBrest
            rw [𝕯]
            refine ⟨hx_not_B B ?_, hQ2_disj_B⟩
            rcases 𝓙.mp hB with h | h
            · simp [h]
            · rcases 𝓄.mp h with rfl | h'
              · simp
              · simp [h']
          · intro B hB
            rcases 𝓄.mp hB with rfl | hBu
            · exact ⟨h2, Q₂, hunused' Q₂ (by simp), x, by simp, rfl⟩
            · obtain ⟨hd, Q, hQp, y, hy, rfl⟩ := hused' B hBu
              exact ⟨hd, Q, hQp, y, by simp [hy], rfl⟩
          · intro Q hQ
            rcases 𝓄.mp hQ with rfl | hQr
            · exact hunused' Q (by simp)
            · exact hunused' Q (by simp [hQr])
          · exact hD'.subset fun z hz => by
              rw [mem_listUnion] at hz ⊢
              rcases hz with ⟨B, hB, hzB⟩
              rcases 𝓄.mp hB with rfl | hBr
              · exact ⟨B, by simp, hzB⟩
              · exact ⟨B, by simp [hBr], hzB⟩
          · rw [𝓱, listUnion_cons, listUnion_append, listUnion_cons, 𝖙]
            rw [𝕁, 𝕁]
            congr 1
            have h1 : Q₂ ∪ (listUnion used' ∪ (Q₁ ∪ listUnion rest)) = listUnion (used' ++ Q₁ :: Q₂ :: rest) := by
              rw [listUnion_append, listUnion_cons, listUnion_cons]; ac_rfl
            rw [h1, hlu']

lemma peel_dissociated {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ} (hm : 0 < m) :
    ∀ (n : ℕ) (A : Finset G), A.card ≤ n →
      ∃ (blocks : List (Finset G)) (R : Finset G),
        blocks.Pairwise Disjoint ∧
        (∀ B ∈ blocks, IsDissociated B ∧ B.card = 200 * m) ∧
        Disjoint R (listUnion blocks) ∧
        R ∪ listUnion blocks = A ∧
        (∀ D ⊆ R, IsDissociated D → D.card < 400 * m) ∧
        (blocks ≠ [] → 200 * m ≤ R.card) := by
  intro n
  induction n with
  | zero =>
    intro A hA
    refine ⟨[], A, 𝕔, fun _ h => (𝕍 h).elim,
      by simp [listUnion], by simp [listUnion], ?_, fun h => (h rfl).elim⟩
    intro D hD _
    have := 𝒤 hD
    omega
  | succ n ih =>
    intro A hA
    by_cases hdim : ∀ D ⊆ A, IsDissociated D → D.card < 400 * m
    · exact ⟨[], A, 𝕔, fun _ h => (𝕍 h).elim,
        by simp [listUnion], by simp [listUnion], hdim, fun h => (h rfl).elim⟩
    · push Not at hdim
      obtain ⟨D, hDA, hDdiss, hDcard⟩ := hdim
      obtain ⟨B, hBD, hBcard⟩ := 𝔺 (show 200 * m ≤ D.card by omega)
      have hBA : B ⊆ A := Subset.trans hBD hDA
      have hBdiss : IsDissociated B := hDdiss.subset hBD
      have hrem_card : (A \ B).card ≤ n := by
        rw [𝓬, 𝓥.mpr hBA, hBcard]; omega
      have hrem_ge : 200 * m ≤ (A \ B).card := by
        have hDB_sub : D \ B ⊆ A \ B := ğ hDA Subset.rfl
        have hDB_card : (D \ B).card = D.card - 200 * m := by
          rw [𝓬, 𝓥.mpr hBD, hBcard]
        have := 𝒤 hDB_sub
        omega
      obtain ⟨blocks', R', hpw', hblks', hdisj', hun', hdim', hR'ge⟩ := ih (A \ B) hrem_card
      refine ⟨B :: blocks', R', ?_, ?_, ?_, ?_, hdim', ?_⟩
      · rw [𝒭]
        refine ⟨fun C hC => ?_, hpw'⟩
        have hC_sub : C ⊆ A \ B := hun' ▸ Subset.trans (subset_listUnion hC) 𝓔
        exact (𝒹 hC_sub 𝖅).symm
      · intro C hC
        rcases 𝓄.mp hC with rfl | hC'
        · exact ⟨hBdiss, hBcard⟩
        · exact hblks' C hC'
      · rw [listUnion_cons, ī]
        have hR'_sub : R' ⊆ A \ B := hun' ▸ 𝒻
        exact ⟨𝒹 hR'_sub 𝖅, hdisj'⟩
      · rw [listUnion_cons, ← 𝕝, 𝖖 R' B, 𝕝,
          hun', 𝕫 hBA]
      · intro _
        by_cases hbe : blocks' = []
        · rw [hbe] at hun'; simp [listUnion] at hun'; rw [hun']; exact hrem_ge
        · exact hR'ge hbe

lemma carve_endpoints {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ} (_hm : 0 < m)
    {unused : List (Finset G)} (hlen : 3 ≤ unused.length)
    (hpw : unused.Pairwise Disjoint) (hcards : ∀ Q ∈ unused, Q.card = 10 * m)
    (hD : IsDissociated (listUnion unused)) {δ : G} (hδ0 : δ ≠ 0) :
    ∃ (D_first D_last : Finset G) (mids : List (Finset G)),
      D_first.card = 2 * m ∧ D_last.card = 2 * m ∧
      (∀ B ∈ mids, IsDissociated B ∧ 2 * m ≤ B.card ∧ B.card ≤ 10 * m) ∧
      1 ≤ mids.length ∧
      (D_first :: mids ++ [D_last]).Pairwise Disjoint ∧
      listUnion (D_first :: mids ++ [D_last]) = listUnion unused ∧
      δ ∉ D_first ∪ D_last ∧
      IsDissociated (insert δ (D_first ∪ D_last)) := by
  cases unused with
  | nil => simp at hlen
  | cons Q₁ t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons Q₂ t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons Q₃ rest =>
        have hpw1 := 𝒭.mp hpw
        have hpw2 := 𝒭.mp hpw1.2
        have hpw3 := 𝒭.mp hpw2.2
        have hd12 : Disjoint Q₁ Q₂ := hpw1.1 Q₂ (by simp)
        have hd13 : Disjoint Q₁ Q₃ := hpw1.1 Q₃ (by simp)
        have hd23 : Disjoint Q₂ Q₃ := hpw2.1 Q₃ (by simp)
        have hpick : ∃ (H₁ H₂ H₃ : Finset G),
            ({H₁, H₂, H₃} : Finset (Finset G)) = {Q₁, Q₂, Q₃} ∧
            (H₁ :: H₂ :: H₃ :: rest).Pairwise Disjoint ∧
            listUnion (H₁ :: H₂ :: H₃ :: rest) = listUnion (Q₁ :: Q₂ :: Q₃ :: rest) ∧
            H₁.card = 10 * m ∧ H₂.card = 10 * m ∧ H₃.card = 10 * m ∧
            δ ∉ H₁ ∧ δ ∉ H₂ := by
          have hc1 : Q₁.card = 10 * m := hcards Q₁ (by simp)
          have hc2 : Q₂.card = 10 * m := hcards Q₂ (by simp)
          have hc3 : Q₃.card = 10 * m := hcards Q₃ (by simp)
          by_cases h1 : δ ∈ Q₁
          · have h2 : δ ∉ Q₂ := 𝒢.mp hd12 h1
            have h3 : δ ∉ Q₃ := 𝒢.mp hd13 h1
            refine ⟨Q₂, Q₃, Q₁, by ext; simp; tauto, ?_, ?_, hc2, hc3, hc1, h2, h3⟩
            · rw [𝒭, 𝒭, 𝒭]
              refine ⟨fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, hpw3.2⟩
              · rcases 𝓄.mp hB with rfl | hB
                · exact hd23
                · rcases 𝓄.mp hB with rfl | hB
                  · exact hd12.symm
                  · exact hpw2.1 B (by simp [hB])
              · rcases 𝓄.mp hB with rfl | hB
                · exact hd13.symm
                · exact hpw3.1 B hB
              · exact hpw1.1 B (by simp [hB])
            · ext z; simp only [listUnion_cons, 𝒸]; tauto
          · by_cases h2 : δ ∈ Q₂
            · have h3 : δ ∉ Q₃ := 𝒢.mp hd23 h2
              refine ⟨Q₁, Q₃, Q₂, by ext; simp; tauto, ?_, ?_, hc1, hc3, hc2, h1, h3⟩
              · rw [𝒭, 𝒭, 𝒭]
                refine ⟨fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, hpw3.2⟩
                · rcases 𝓄.mp hB with rfl | hB
                  · exact hd13
                  · rcases 𝓄.mp hB with rfl | hB
                    · exact hd12
                    · exact hpw1.1 B (by simp [hB])
                · rcases 𝓄.mp hB with rfl | hB
                  · exact hd23.symm
                  · exact hpw3.1 B hB
                · exact hpw2.1 B (by simp [hB])
              · ext z; simp only [listUnion_cons, 𝒸]; tauto
            · refine ⟨Q₁, Q₂, Q₃, rfl, hpw, rfl, hc1, hc2, hc3, h1, h2⟩
        obtain ⟨H₁, H₂, H₃, _, hpwH, hluH, hcH1, hcH2, hcH3, hδ1, hδ2⟩ := hpick
        have hpwH1 := 𝒭.mp hpwH
        have hpwH2 := 𝒭.mp hpwH1.2
        have hH12_disj : Disjoint H₁ H₂ := hpwH1.1 H₂ (by simp)
        have hH12_diss : IsDissociated (H₁ ∪ H₂) := by
          rw [← hluH] at hD
          exact hD.subset (𝕙 (subset_listUnion (by simp)) (subset_listUnion (by simp)))
        have hfinish : ∀ (H : Finset G) (others : List (Finset G)),
            H.card = 10 * m → δ ∉ H → IsDissociated (insert δ H) →
            (H :: others).Pairwise Disjoint →
            listUnion (H :: others) = listUnion (Q₁ :: Q₂ :: Q₃ :: rest) →
            1 ≤ others.length →
            (∀ B ∈ others, B.card = 10 * m) →
            ∃ (D_first D_last : Finset G) (mids : List (Finset G)),
              D_first.card = 2 * m ∧ D_last.card = 2 * m ∧
              (∀ B ∈ mids, IsDissociated B ∧ 2 * m ≤ B.card ∧ B.card ≤ 10 * m) ∧
              1 ≤ mids.length ∧
              (D_first :: mids ++ [D_last]).Pairwise Disjoint ∧
              listUnion (D_first :: mids ++ [D_last]) = listUnion (Q₁ :: Q₂ :: Q₃ :: rest) ∧
              δ ∉ D_first ∪ D_last ∧
              IsDissociated (insert δ (D_first ∪ D_last)) := by
          intro H others hHc hδH hδH_diss hpwHo hluHo hoth_len hoth_cards
          obtain ⟨D_first, H_rem1, hdf_disj, hdf_un, hdf_c, hrem1_c⟩ :=
            split_finset_card H (show 2 * m ≤ H.card by omega)
          obtain ⟨D_last, D_mid, hdl_disj, hdl_un, hdl_c, hdmid_c⟩ :=
            split_finset_card H_rem1 (show 2 * m ≤ H_rem1.card by omega)
          have hdf_sub : D_first ⊆ H := hdf_un ▸ 𝒻
          have hrem1_sub : H_rem1 ⊆ H := hdf_un ▸ 𝓔
          have hdl_sub : D_last ⊆ H := Subset.trans (hdl_un ▸ 𝒻) hrem1_sub
          have hdmid_sub : D_mid ⊆ H := Subset.trans (hdl_un ▸ 𝓔) hrem1_sub
          have hpwHo' := 𝒭.mp hpwHo
          refine ⟨D_first, D_last, D_mid :: others, hdf_c, hdl_c, ?_, by simp, ?_, ?_, ?_, ?_⟩
          · intro B hB
            rcases 𝓄.mp hB with rfl | hBo
            · refine ⟨(hD.subset (hluHo ▸ Subset.trans hdmid_sub (subset_listUnion (by simp)))), by omega, by omega⟩
            · refine ⟨hD.subset (hluHo ▸ subset_listUnion (by simp [hBo])), by have := hoth_cards B hBo; omega, by have := hoth_cards B hBo; omega⟩
          · rw [𝓱, 𝒭, 𝓱, 𝒭, 𝓚]
            refine ⟨fun B hB => ?_, fun B hB => ?_, hpwHo'.2, 𝖂 _ _, fun a ha b hb => ?_⟩
            · rcases 𝓄.mp hB with rfl | hB'
              · exact 𝓋 (hdl_un ▸ 𝓔) hdf_disj
              · rcases 𝓙.mp hB' with hBo | hBl
                · exact 𝒹 hdf_sub (hpwHo'.1 B hBo)
                · rw [𝓮] at hBl; subst hBl
                  exact 𝓋 (hdl_un ▸ 𝒻) hdf_disj
            · rcases 𝓙.mp hB with hBo | hBl
              · exact 𝒹 hdmid_sub (hpwHo'.1 B hBo)
              · rw [𝓮] at hBl; subst hBl
                exact hdl_disj.symm
            · rw [𝓮] at hb; subst hb
              exact (𝒹 hdl_sub (hpwHo'.1 a ha)).symm
          · rw [← hluHo, 𝓱, listUnion_cons, listUnion_cons, listUnion_append,
              listUnion_cons, listUnion_singleton, ← hdf_un, ← hdl_un]
            ac_rfl
          · intro hmem
            rcases 𝒸.mp hmem with h | h
            · exact hδH (hdf_sub h)
            · exact hδH (hdl_sub h)
          · exact hδH_diss.subset (Ħ δ (𝕙 hdf_sub hdl_sub))
        rcases dissociated_absorb_one hH12_disj hH12_diss hδ0 with h1 | h2
        · refine hfinish H₁ (H₂ :: H₃ :: rest) hcH1 hδ1 h1 hpwH hluH (by simp) ?_
          intro B hB
          rcases 𝓄.mp hB with rfl | hB'
          · exact hcH2
          · rcases 𝓄.mp hB' with rfl | hBr
            · exact hcH3
            · exact hcards B (by simp [hBr])
        · have hpw_swap : (H₂ :: H₁ :: H₃ :: rest).Pairwise Disjoint := by
            rw [𝒭, 𝒭]
            refine ⟨fun B hB => ?_, fun B hB => ?_, hpwH2.2⟩
            · rcases 𝓄.mp hB with rfl | hB'
              · exact hH12_disj.symm
              · exact hpwH2.1 B hB'
            · exact hpwH1.1 B (by simp [hB])
          have hlu_swap : listUnion (H₂ :: H₁ :: H₃ :: rest) = listUnion (Q₁ :: Q₂ :: Q₃ :: rest) := by
            rw [← hluH]; ext z; simp only [listUnion_cons, 𝒸]; tauto
          refine hfinish H₂ (H₁ :: H₃ :: rest) hcH2 hδ2 h2 hpw_swap hlu_swap (by simp) ?_
          intro B hB
          rcases 𝓄.mp hB with rfl | hB'
          · exact hcH1
          · rcases 𝓄.mp hB' with rfl | hBr
            · exact hcH3
            · exact hcards B (by simp [hBr])

lemma exists_two_avoiding_int (P Forb : Finset ℤ) (hP : 2 ≤ P.card)
    (hF : Forb.card < 2 * P.card - 3) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ ∧ p₁ + p₂ ∉ Forb := by
  let S := P.offDiag.image fun q : ℤ × ℤ => q.1 + q.2
  have hS : 2 * P.card - 3 ≤ S.card := card_restricted_sumset_ge P hP
  have hne : (S \ Forb).Nonempty := by
    rw [← 𝓗]
    have h1 := 𝓾 S Forb
    have h2 : (S ∩ Forb).card ≤ Forb.card := 𝒤 𝔏
    omega
  obtain ⟨z, hz⟩ := hne
  rw [𝓂] at hz
  rcases 𝒠.mp hz.1 with ⟨⟨p₁, p₂⟩, hmem, rfl⟩
  rw [𝕟] at hmem
  exact ⟨p₁, hmem.1, p₂, hmem.2.1, hmem.2.2, hz.2⟩

lemma centerInt_sum_eq {k : ℕ} [NeZero k] (S : Finset (ZMod k))
    (hsmall : 2 * (∑ x ∈ S, |centerInt k x|) < (k : ℤ)) :
    centerInt k (∑ x ∈ S, x) = ∑ x ∈ S, centerInt k x := by
  have hcast : (((∑ x ∈ S, centerInt k x : ℤ) : ZMod k)) = ∑ x ∈ S, x := by
    simp [centerInt_cast]
  rw [← hcast]
  apply centerInt_of_int
  · have h1 := neg_abs_le (∑ x ∈ S, centerInt k x)
    have h2 := 𝔀 (fun x => centerInt k x) S
    omega
  · have h1 := le_abs_self (∑ x ∈ S, centerInt k x)
    have h2 := 𝔀 (fun x => centerInt k x) S
    omega

lemma centerInt_add_eq {k : ℕ} [NeZero k] {a b : ZMod k}
    (hsmall : 2 * (|centerInt k a| + |centerInt k b|) < (k : ℤ)) :
    centerInt k (a + b) = centerInt k a + centerInt k b := by
  have hcast : ((centerInt k a + centerInt k b : ℤ) : ZMod k) = a + b := by
    simp [centerInt_cast]
  rw [← hcast]
  apply centerInt_of_int
  · have := neg_abs_le (centerInt k a); have := neg_abs_le (centerInt k b); omega
  · have := le_abs_self (centerInt k a); have := le_abs_self (centerInt k b); omega

lemma choose_absorption {k m A_card : ℕ} (hk : 2 ≤ k) (hm : 100 ≤ m)
    (P₀ N₀ : Finset (ZMod k)) (δ₀ : ZMod k)
    (hdisj : Disjoint P₀ N₀) (hcard_le : P₀.card + N₀.card ≤ A_card)
    (hP₀_big : 100 * m ≤ P₀.card) (hN₀_le : N₀.card ≤ P₀.card)
    (_hP₀_pos : ∀ x ∈ P₀, 0 < centerInt k x) (_hN₀_neg : ∀ y ∈ N₀, centerInt k y < 0)
    (hbd_P : ∀ x ∈ P₀, |centerInt k x| * (100 * (A_card + 1 : ℤ)) ≤ (k : ℤ))
    (hbd_N : ∀ y ∈ N₀, |centerInt k y| * (100 * (A_card + 1 : ℤ)) ≤ (k : ℤ))
    (hbd_δ : |centerInt k δ₀| * (100 * (A_card + 1 : ℤ)) ≤ (k : ℤ)) :
    ∃ xs : List (ZMod k),
      xs.Nodup ∧ xs.length ≤ 11 ∧ xs.toFinset ⊆ P₀ ∪ N₀ ∧
      let P₁ := P₀ \ xs.toFinset
      let N₁ := N₀ \ xs.toFinset
      let δ₁ := δ₀ + ∑ x ∈ xs.toFinset, x
      P₁.Nonempty ∧
      centerInt k δ₁ ≠ 0 ∧
      16 * |centerInt k δ₁| < (k : ℤ) ∧
      (∀ x ∈ P₁, centerInt k δ₁ ≠ -centerInt k x) ∧
      (∀ y ∈ N₁, centerInt k δ₁ ≠ -centerInt k y) ∧
      (P₁.Nonempty → centerInt k δ₁ ≠ -(∑ y ∈ N₁, centerInt k y)) ∧
      (N₁.Nonempty → centerInt k δ₁ ≠ -(∑ x ∈ P₁, centerInt k x)) := by
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA_big : (10000 : ℤ) ≤ A_card := by exact_mod_cast (show 10000 ≤ A_card by omega)
  have hbd_PN : ∀ x ∈ P₀ ∪ N₀, |centerInt k x| * (100 * (A_card + 1 : ℤ)) ≤ (k : ℤ) := by
    intro x hx; rcases 𝒸.mp hx with h | h
    · exact hbd_P x h
    · exact hbd_N x h
  have hcenter_shift : ∀ (S : Finset (ZMod k)), S ⊆ P₀ ∪ N₀ → S.card ≤ 11 →
      centerInt k (δ₀ + ∑ x ∈ S, x) = centerInt k δ₀ + ∑ x ∈ S, centerInt k x ∧
      16 * |centerInt k (δ₀ + ∑ x ∈ S, x)| < (k : ℤ) := by
    intro S hS hSc
    have hsum_abs : (∑ x ∈ S, |centerInt k x|) * (100 * (A_card + 1 : ℤ)) ≤ (S.card : ℤ) * (k : ℤ) := by
      rw [𝓜]
      calc ∑ x ∈ S, |centerInt k x| * (100 * (A_card + 1 : ℤ))
          ≤ ∑ _x ∈ S, (k : ℤ) := 𝒺 fun x hx => hbd_PN x (hS hx)
        _ = (S.card : ℤ) * (k : ℤ) := by simp
    have hsum_small : 2 * (∑ x ∈ S, |centerInt k x|) < (k : ℤ) := by
      have hScZ : (S.card : ℤ) ≤ 11 := by exact_mod_cast hSc
      have h11k : (S.card : ℤ) * (k : ℤ) ≤ 11 * (k : ℤ) :=
        mul_le_mul_of_nonneg_right hScZ (le_of_lt hkpos)
      have hMpos : (0 : ℤ) < 100 * (A_card + 1 : ℤ) := by omega
      have hltM : 2 * (∑ x ∈ S, |centerInt k x|) * (100 * (A_card + 1 : ℤ)) <
          (k : ℤ) * (100 * (A_card + 1 : ℤ)) := by
        have h1 : 2 * (∑ x ∈ S, |centerInt k x|) * (100 * (A_card + 1 : ℤ)) ≤ 22 * (k : ℤ) := by linarith
        have h2 : 22 * (k : ℤ) < (k : ℤ) * (100 * (A_card + 1 : ℤ)) := by
          have : (22 : ℤ) < 100 * (A_card + 1 : ℤ) := by omega
          calc 22 * (k : ℤ) = (k : ℤ) * 22 := mul_comm _ _
            _ < (k : ℤ) * (100 * (A_card + 1 : ℤ)) := mul_lt_mul_of_pos_left this hkpos
        linarith
      exact lt_of_mul_lt_mul_right hltM (le_of_lt hMpos)
    have hS_eq : centerInt k (∑ x ∈ S, x) = ∑ x ∈ S, centerInt k x := centerInt_sum_eq S hsum_small
    have hS_abs : |centerInt k (∑ x ∈ S, x)| ≤ ∑ x ∈ S, |centerInt k x| := by
      rw [hS_eq]; exact 𝔀 _ _
    have htot_mul : (|centerInt k δ₀| + ∑ x ∈ S, |centerInt k x|) * (100 * (A_card + 1 : ℤ)) ≤ 12 * (k : ℤ) := by
      have hScZ : (S.card : ℤ) ≤ 11 := by exact_mod_cast hSc
      have h11k : (S.card : ℤ) * (k : ℤ) ≤ 11 * (k : ℤ) :=
        mul_le_mul_of_nonneg_right hScZ (le_of_lt hkpos)
      rw [add_mul]; linarith
    have hMpos : (0 : ℤ) < 100 * (A_card + 1 : ℤ) := by omega
    have hpair_small : 2 * (|centerInt k δ₀| + |centerInt k (∑ x ∈ S, x)|) < (k : ℤ) := by
      have hle : 2 * (|centerInt k δ₀| + |centerInt k (∑ x ∈ S, x)|) * (100 * (A_card + 1 : ℤ)) ≤ 24 * (k : ℤ) := by
        have h1 : |centerInt k δ₀| + |centerInt k (∑ x ∈ S, x)| ≤ |centerInt k δ₀| + ∑ x ∈ S, |centerInt k x| := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hMpos)
        linarith
      have h24 : 24 * (k : ℤ) < (k : ℤ) * (100 * (A_card + 1 : ℤ)) := by
        calc 24 * (k : ℤ) = (k : ℤ) * 24 := mul_comm _ _
          _ < (k : ℤ) * (100 * (A_card + 1 : ℤ)) := mul_lt_mul_of_pos_left (by omega) hkpos
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hle h24) (le_of_lt hMpos)
    have hadd_eq : centerInt k (δ₀ + ∑ x ∈ S, x) = centerInt k δ₀ + ∑ x ∈ S, centerInt k x := by
      rw [centerInt_add_eq hpair_small, hS_eq]
    refine ⟨hadd_eq, ?_⟩
    have habs_tot : |centerInt k (δ₀ + ∑ x ∈ S, x)| ≤ |centerInt k δ₀| + ∑ x ∈ S, |centerInt k x| := by
      rw [hadd_eq]
      have h_tri := abs_add_le (centerInt k δ₀) (∑ x ∈ S, centerInt k x)
      have h_sum := 𝔀 (fun x => centerInt k x) S
      linarith
    have h16_le : 16 * |centerInt k (δ₀ + ∑ x ∈ S, x)| * (100 * (A_card + 1 : ℤ)) ≤ 192 * (k : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right habs_tot (le_of_lt hMpos)
      linarith
    have h192 : 192 * (k : ℤ) < (k : ℤ) * (100 * (A_card + 1 : ℤ)) := by
      calc 192 * (k : ℤ) = (k : ℤ) * 192 := mul_comm _ _
        _ < (k : ℤ) * (100 * (A_card + 1 : ℤ)) := mul_lt_mul_of_pos_left (by omega) hkpos
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h16_le h192) (le_of_lt hMpos)
  have hci_inj : 𝓀 (centerInt k) := fun a b hab => by
    rw [← centerInt_cast k a, ← centerInt_cast k b, hab]
  let PZ : Finset ℤ := P₀.image (centerInt k)
  have hPZ_card : PZ.card = P₀.card := 𝒦 _ hci_inj
  by_cases hN_small : N₀.card < 10
  ·
    let c_mid : ℤ := centerInt k δ₀ + ∑ y ∈ N₀, centerInt k y
    let Forb : Finset ℤ := insert (-c_mid) (P₀.image fun x => -centerInt k x - c_mid)
    have hForb_card : Forb.card < 2 * PZ.card - 3 := by
      have h1 : Forb.card ≤ (P₀.image fun x => -centerInt k x - c_mid).card + 1 := 𝔳 _ _
      have h2 : (P₀.image fun x => -centerInt k x - c_mid).card ≤ P₀.card := 𝒷
      omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hzne, hznot⟩ := exists_two_avoiding_int PZ Forb (by omega) hForb_card
    rcases 𝒠.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases 𝒠.mp hz₂ with ⟨p₂, hp₂, rfl⟩
    have hp12 : p₁ ≠ p₂ := fun h => hzne (by rw [h])
    let xs : List (ZMod k) := p₁ :: p₂ :: N₀.toList
    have hxs_nd : xs.Nodup := by
      rw [𝔦, 𝔦]
      refine ⟨?_, ?_, 𝖌 N₀⟩
      · intro hm; rcases 𝓄.mp hm with rfl | hm'
        · exact hp12 rfl
        · exact 𝒢.mp hdisj hp₁ (𝔐.mp hm')
      · intro hm; exact 𝒢.mp hdisj hp₂ (𝔐.mp hm)
    have hxs_len : xs.length ≤ 11 := by simp [xs, 𝕘]; omega
    have hxs_fs : xs.toFinset = insert p₁ (insert p₂ N₀) := by
      ext z; simp [xs]
    have hxs_sub : xs.toFinset ⊆ P₀ ∪ N₀ := by
      rw [hxs_fs]; intro z hz
      simp only [𝒵] at hz
      rcases hz with rfl | rfl | hz
      · exact 𝒩 _ hp₁
      · exact 𝒩 _ hp₂
      · exact 𝒶 _ hz
    have hxs_card : xs.toFinset.card ≤ 11 := by
      rw [𝒲 hxs_nd]; exact hxs_len
    obtain ⟨hδ_eq, hδ_small⟩ := hcenter_shift xs.toFinset hxs_sub hxs_card
    have hδ_val : centerInt k (δ₀ + ∑ x ∈ xs.toFinset, x) = c_mid + centerInt k p₁ + centerInt k p₂ := by
      rw [hδ_eq, hxs_fs]
      have hp1_not : p₁ ∉ insert p₂ N₀ := by
        intro hm; rcases 𝒵.mp hm with rfl | hm'
        · exact hp12 rfl
        · exact 𝒢.mp hdisj hp₁ hm'
      have hp2_not : p₂ ∉ N₀ := 𝒢.mp hdisj hp₂
      rw [𝓵 hp1_not, 𝓵 hp2_not]
      dsimp only [c_mid]; ring
    have hN1_empty : N₀ \ xs.toFinset = ∅ := by
      ext y
      simp only [hxs_fs, 𝓂, 𝒵, 𝓣, iff_false, not_and, not_not]
      intro hy; exact Or.inr (Or.inr hy)
    have hP1_ne : (P₀ \ xs.toFinset).Nonempty := by
      rw [← 𝓗]
      have h1 := 𝓾 P₀ xs.toFinset
      have h2 : (P₀ ∩ xs.toFinset).card ≤ xs.toFinset.card := 𝒤 𝔏
      omega
    have hδ_ne0 : centerInt k (δ₀ + ∑ x ∈ xs.toFinset, x) ≠ 0 := by
      rw [hδ_val]; intro h0
      exact hznot (𝒵.mpr (Or.inl (by omega)))
    refine ⟨xs, hxs_nd, hxs_len, hxs_sub, hP1_ne, hδ_ne0, hδ_small, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hδ_val]; intro heq
      have hxP0 : x ∈ P₀ := (𝓂.mp hx).1
      exact hznot (𝒵.mpr (Or.inr (𝒠.mpr ⟨x, hxP0, by omega⟩)))
    · intro y hy; rw [hN1_empty] at hy; exact (𝓣 y hy).elim
    · intro _; rw [hN1_empty]; simpa using hδ_ne0
    · intro hne; rw [hN1_empty] at hne; exact (Ĥ hne).elim
  ·
    push Not at hN_small
    obtain ⟨N₆, hN₆_sub, hN₆_card⟩ := 𝔺 (show 6 ≤ N₀.card by omega)
    let N_a := N₀ \ N₆
    have hNa_card : N_a.card = N₀.card - 6 := by
      rw [𝓬, 𝓥.mpr hN₆_sub, hN₆_card]
    let c_a : ℤ := centerInt k δ₀ + ∑ y ∈ N₆, centerInt k y
    let S_P0 : ℤ := ∑ x ∈ P₀, centerInt k x
    have hn1_ex : ∃ n₁ ∈ N_a, c_a + centerInt k n₁ ≠ -S_P0 := by
      by_contra hall; push Not at hall
      have h2 : 2 ≤ N_a.card := by omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := ģ.mp (by omega : 1 < N_a.card)
      have e1 := hall y₁ hy₁; have e2 := hall y₂ hy₂
      exact hne (hci_inj (by omega))
    obtain ⟨n₁, hn₁_Na, hn₁_ok⟩ := hn1_ex
    have hn₁_N0 : n₁ ∈ N₀ := (𝓂.mp hn₁_Na).1
    have hn₁_not6 : n₁ ∉ N₆ := (𝓂.mp hn₁_Na).2
    let N₁ := N_a.erase n₁
    have hN₁_card : N₁.card = N₀.card - 7 := by
      rw [𝒿 hn₁_Na, hNa_card]; omega
    let c_b : ℤ := c_a + centerInt k n₁
    let S_N1 : ℤ := ∑ y ∈ N₁, centerInt k y
    let UForb : Finset ℤ :=
      (P₀.image fun x => -centerInt k x - c_b) ∪ (N₁.image fun y => -centerInt k y - c_b)
    let Forb : Finset ℤ := insert (-c_b) (insert (-S_N1 - c_b) UForb)
    have hForb_card : Forb.card < 2 * PZ.card - 3 := by
      have h1a : Forb.card ≤ (insert (-S_N1 - c_b) UForb).card + 1 := 𝔳 _ _
      have h1b : (insert (-S_N1 - c_b) UForb).card ≤ UForb.card + 1 := 𝔳 _ _
      have h2 : UForb.card ≤ (P₀.image fun x => -centerInt k x - c_b).card +
          (N₁.image fun y => -centerInt k y - c_b).card := 𝓈 _ _
      have h3 : (P₀.image fun x => -centerInt k x - c_b).card ≤ P₀.card := 𝒷
      have h4 : (N₁.image fun y => -centerInt k y - c_b).card ≤ N₁.card := 𝒷
      omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hzne, hznot⟩ := exists_two_avoiding_int PZ Forb (by omega) hForb_card
    rcases 𝒠.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases 𝒠.mp hz₂ with ⟨p₂, hp₂, rfl⟩
    have hp12 : p₁ ≠ p₂ := fun h => hzne (by rw [h])
    let xs : List (ZMod k) := p₁ :: p₂ :: n₁ :: N₆.toList
    have hxs_nd : xs.Nodup := by
      rw [𝔦, 𝔦, 𝔦]
      refine ⟨?_, ?_, ?_, 𝖌 N₆⟩
      · intro hm; rcases 𝓄.mp hm with rfl | hm
        · exact hp12 rfl
        · rcases 𝓄.mp hm with rfl | hm
          · exact 𝒢.mp hdisj hp₁ hn₁_N0
          · exact 𝒢.mp hdisj hp₁ (hN₆_sub (𝔐.mp hm))
      · intro hm; rcases 𝓄.mp hm with rfl | hm
        · exact 𝒢.mp hdisj hp₂ hn₁_N0
        · exact 𝒢.mp hdisj hp₂ (hN₆_sub (𝔐.mp hm))
      · intro hm; exact hn₁_not6 (𝔐.mp hm)
    have hxs_len : xs.length ≤ 11 := by simp [xs, 𝕘, hN₆_card]
    have hxs_fs : xs.toFinset = insert p₁ (insert p₂ (insert n₁ N₆)) := by
      ext z; simp [xs]
    have hxs_sub : xs.toFinset ⊆ P₀ ∪ N₀ := by
      rw [hxs_fs]; intro z hz
      simp only [𝒵] at hz
      rcases hz with rfl | rfl | rfl | hz
      · exact 𝒩 _ hp₁
      · exact 𝒩 _ hp₂
      · exact 𝒶 _ hn₁_N0
      · exact 𝒶 _ (hN₆_sub hz)
    have hxs_card : xs.toFinset.card ≤ 11 := by
      rw [𝒲 hxs_nd]; exact hxs_len
    obtain ⟨hδ_eq, hδ_small⟩ := hcenter_shift xs.toFinset hxs_sub hxs_card
    have hδ_val : centerInt k (δ₀ + ∑ x ∈ xs.toFinset, x) = c_b + centerInt k p₁ + centerInt k p₂ := by
      rw [hδ_eq, hxs_fs]
      have hp1_not : p₁ ∉ insert p₂ (insert n₁ N₆) := by
        intro hm; simp only [𝒵] at hm
        rcases hm with rfl | rfl | hm
        · exact hp12 rfl
        · exact 𝒢.mp hdisj hp₁ hn₁_N0
        · exact 𝒢.mp hdisj hp₁ (hN₆_sub hm)
      have hp2_not : p₂ ∉ insert n₁ N₆ := by
        intro hm; simp only [𝒵] at hm
        rcases hm with rfl | hm
        · exact 𝒢.mp hdisj hp₂ hn₁_N0
        · exact 𝒢.mp hdisj hp₂ (hN₆_sub hm)
      rw [𝓵 hp1_not, 𝓵 hp2_not, 𝓵 hn₁_not6]
      dsimp only [c_b, c_a]; ring
    have hN1_eq : N₀ \ xs.toFinset = N₁ := by
      ext y; simp only [N₁, N_a, hxs_fs, 𝓂, 𝒾, 𝒵]
      constructor
      · rintro ⟨hyN0, hnot⟩
        push Not at hnot
        exact ⟨hnot.2.2.1, hyN0, hnot.2.2.2⟩
      · rintro ⟨hyn1, hyN0, hy6⟩
        refine ⟨hyN0, fun h => ?_⟩
        rcases h with rfl | rfl | rfl | h
        · exact 𝒢.mp hdisj hp₁ hyN0
        · exact 𝒢.mp hdisj hp₂ hyN0
        · exact hyn1 rfl
        · exact hy6 h
    have hP1_eq : P₀ \ xs.toFinset = (P₀.erase p₁).erase p₂ := by
      ext x; simp only [hxs_fs, 𝓂, 𝒾, 𝒵]
      constructor
      · rintro ⟨hxP0, hnot⟩; push Not at hnot; exact ⟨hnot.2.1, hnot.1, hxP0⟩
      · rintro ⟨hxp2, hxp1, hxP0⟩
        refine ⟨hxP0, fun h => ?_⟩
        rcases h with rfl | rfl | rfl | h
        · exact hxp1 rfl
        · exact hxp2 rfl
        · exact 𝒢.mp hdisj hxP0 hn₁_N0
        · exact 𝒢.mp hdisj hxP0 (hN₆_sub h)
    have hP1_ne : (P₀ \ xs.toFinset).Nonempty := by
      rw [← 𝓗]
      have h1 := 𝓾 P₀ xs.toFinset
      have h2 : (P₀ ∩ xs.toFinset).card ≤ xs.toFinset.card := 𝒤 𝔏
      omega
    have hP1_sum : ∑ x ∈ P₀ \ xs.toFinset, centerInt k x = S_P0 - centerInt k p₁ - centerInt k p₂ := by
      rw [hP1_eq]
      have hp2_in : p₂ ∈ P₀.erase p₁ := 𝒾.mpr ⟨hp12.symm, hp₂⟩
      have h1 := 𝓓 (P₀.erase p₁) (centerInt k) hp2_in
      have h2 := 𝓓 P₀ (centerInt k) hp₁
      dsimp only [S_P0]; omega
    refine ⟨xs, hxs_nd, hxs_len, hxs_sub, hP1_ne, ?_, hδ_small, ?_, ?_, ?_, ?_⟩
    · rw [hδ_val]; intro h0; exact hznot (𝒵.mpr (Or.inl (by omega)))
    · intro x hx
      rw [hδ_val]; intro heq
      have hxP0 : x ∈ P₀ := (𝓂.mp hx).1
      exact hznot (𝒵.mpr (Or.inr (𝒵.mpr (Or.inr
        (𝒩 _ (𝒠.mpr ⟨x, hxP0, by omega⟩))))))
    · intro y hy
      rw [hN1_eq] at hy
      rw [hδ_val]; intro heq
      exact hznot (𝒵.mpr (Or.inr (𝒵.mpr (Or.inr
        (𝒶 _ (𝒠.mpr ⟨y, hy, by omega⟩))))))
    · intro _; rw [hN1_eq, hδ_val]; intro heq
      exact hznot (𝒵.mpr (Or.inr (𝒵.mpr (Or.inl (by dsimp only [S_N1] at *; omega)))))
    · intro _; rw [hδ_val, hP1_sum]; omega

lemma negate_structure_decomp {k m : ℕ} (hk : 2 ≤ k) (A : Finset (ZMod k)) (hAne : A.Nonempty)
    (u₀ : (ZMod k)ˣ) (P₁ N₁ : Finset (ZMod k)) (D_all : List (Finset (ZMod k)))
    (hpw_Dall : D_all.Pairwise Disjoint)
    (hPN1_disj : Disjoint P₁ N₁)
    (hPN1_disj_D : Disjoint (P₁ ∪ N₁) (listUnion D_all))
    (hPN1_un_D : P₁ ∪ N₁ ∪ listUnion D_all = A.image (fun y => (u₀ : ZMod k) * y))
    (hDall_len : 3 ≤ D_all.length)
    (hDall_blks : ∀ B ∈ D_all, IsDissociated B ∧ 2 * m ≤ B.card ∧ B.card ≤ 200 * m)
    (hDall_ne : D_all ≠ [])
    (hdf_c : (D_all.head hDall_ne).card = 2 * m)
    (hdl_c : (D_all.getLast hDall_ne).card = 2 * m)
    (hδ1_not_fl : (∑ x ∈ listUnion D_all, x) ∉ D_all.head hDall_ne ∪ D_all.getLast hDall_ne)
    (hδ1_diss_fl : IsDissociated (insert (∑ x ∈ listUnion D_all, x) (D_all.head hDall_ne ∪ D_all.getLast hDall_ne)))
    (hP1_bd : ∀ x ∈ P₁, 0 < centerInt k x ∧ centerInt k x * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ))
    (hN1_bd : ∀ y ∈ N₁, centerInt k y < 0 ∧ (-centerInt k y) * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ))
    (hδ1_neg : centerInt k (∑ x ∈ listUnion D_all, x) < 0)
    (hδ1_small : 16 * |centerInt k (∑ x ∈ listUnion D_all, x)| < (k : ℤ))
    (hδ1_notP : ∀ x ∈ P₁, centerInt k (∑ x ∈ listUnion D_all, x) ≠ -centerInt k x)
    (hδ1_notSumP : N₁.Nonempty → centerInt k (∑ x ∈ listUnion D_all, x) ≠ -(∑ x ∈ P₁, centerInt k x)) :
    ∃ (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (D : List (Finset (ZMod k))),
      let A' := A.image (fun y => (u : ZMod k) * y)
      let δ : ZMod k := ∑ x ∈ listUnion D, x
      D.Pairwise Disjoint ∧
      Disjoint P N ∧ Disjoint (P ∪ N) (listUnion D) ∧ P ∪ N ∪ listUnion D = A' ∧
      3 ≤ D.length ∧
      (∀ B ∈ D, IsDissociated B ∧ 2 * m ≤ B.card ∧ B.card ≤ 200 * m) ∧
      (∃ hDne : D ≠ [], (D.head hDne).card = 2 * m ∧ (D.getLast hDne).card = 2 * m ∧
        δ ∉ D.head hDne ∪ D.getLast hDne ∧
        IsDissociated (insert δ (D.head hDne ∪ D.getLast hDne))) ∧
      (∀ x ∈ P, 0 < centerInt k x ∧ centerInt k x * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ)) ∧
      (∀ y ∈ N, centerInt k y < 0 ∧ (-centerInt k y) * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ)) ∧
      0 < centerInt k δ ∧ 16 * centerInt k δ < (k : ℤ) ∧
      (∀ y ∈ N, centerInt k δ ≠ -centerInt k y) ∧
      (P.Nonempty → centerInt k δ ≠ -(∑ y ∈ N, centerInt k y)) := by
  have : NeZero k := ⟨by omega⟩
  let δ₁ := ∑ x ∈ listUnion D_all, x
  let u := -u₀
  let P := N₁.image (-·)
  let N := P₁.image (-·)
  let D := D_all.map fun B => B.image (-·)
  have hlu_D : listUnion D = (listUnion D_all).image (-·) := by
    ext z; simp only [mem_listUnion, 𝒠, D, 𝕥]
    constructor
    · rintro ⟨C, ⟨B, hB, rfl⟩, hz⟩; rcases 𝒠.mp hz with ⟨y, hy, rfl⟩; exact ⟨y, ⟨B, hB, hy⟩, rfl⟩
    · rintro ⟨y, ⟨B, hB, hy⟩, rfl⟩; exact ⟨B.image (-·), ⟨B, hB, rfl⟩, 𝒰 _ hy⟩
  have hδ_eq_neg : ∑ x ∈ listUnion D, x = -δ₁ := by
    rw [hlu_D, 𝓑 (fun a _ b _ e => neg_injective e), 𝔈]
  have hcenter_δ_neg : centerInt k (-δ₁) = -centerInt k δ₁ := by
    apply centerInt_neg_eq; dsimp only [δ₁]; have := abs_of_neg hδ1_neg; omega
  have hlt_of_bd : ∀ z : ZMod k, |centerInt k z| * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) →
      2 * |centerInt k z| < (k : ℤ) := by
    intro z hbd
    have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
    have hA1 : (2 : ℤ) ≤ A.card + 1 := by exact_mod_cast (show 2 ≤ A.card + 1 by have := hAne.card_pos; omega)
    nlinarith
  have hcenter_P : ∀ x ∈ P, 0 < centerInt k x ∧ centerInt k x * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) := by
    intro x hx; rcases 𝒠.mp hx with ⟨y, hy, rfl⟩
    obtain ⟨hy_neg, hy_bd⟩ := hN1_bd y hy
    have habs : |centerInt k y| = -centerInt k y := abs_of_neg hy_neg
    have hlt := hlt_of_bd y (by rw [habs]; exact hy_bd)
    rw [centerInt_neg_eq hlt]
    exact ⟨by omega, hy_bd⟩
  have hcenter_N : ∀ y ∈ N, centerInt k y < 0 ∧ (-centerInt k y) * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) := by
    intro y hy; rcases 𝒠.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨hx_pos, hx_bd⟩ := hP1_bd x hx
    have habs : |centerInt k x| = centerInt k x := abs_of_pos hx_pos
    have hlt := hlt_of_bd x (by rw [habs]; exact hx_bd)
    rw [centerInt_neg_eq hlt, neg_neg]
    exact ⟨by omega, hx_bd⟩
  have hneg_smul : ∀ S : Finset (ZMod k), S.image (-·) = S.image (fun x => ((-1 : (ZMod k)ˣ) : ZMod k) * x) := by
    intro S; ext z; simp [Units.val_neg]
  refine ⟨u, P, N, D, ?_, ?_, ?_, ?_, by simp [D, hDall_len], ?_, ?_, hcenter_P, hcenter_N, ?_, ?_, ?_, ?_⟩
  · rw [𝖟]
    exact hpw_Dall.imp fun {a b} hab => by
      rw [𝒢]; intro z hz1 hz2
      rcases 𝒠.mp hz1 with ⟨y₁, hy₁, heq1⟩
      rcases 𝒠.mp hz2 with ⟨y₂, hy₂, heq2⟩
      exact 𝒢.mp hab hy₁ ((neg_injective (heq1.trans heq2.symm)) ▸ hy₂)
  · rw [𝒢]; intro z hz1 hz2
    rcases 𝒠.mp hz1 with ⟨y₁, hy₁, heq1⟩
    rcases 𝒠.mp hz2 with ⟨y₂, hy₂, heq2⟩
    exact 𝒢.mp hPN1_disj.symm hy₁ ((neg_injective (heq1.trans heq2.symm)) ▸ hy₂)
  · rw [hlu_D, 𝒢]; intro z hz1 hz2
    rcases 𝒠.mp hz2 with ⟨y₂, hy₂, rfl⟩
    rcases 𝒸.mp hz1 with h | h
    · rcases 𝒠.mp h with ⟨y₁, hy₁, heq⟩
      exact 𝒢.mp hPN1_disj_D (𝒶 _ hy₁) ((neg_injective heq) ▸ hy₂)
    · rcases 𝒠.mp h with ⟨y₁, hy₁, heq⟩
      exact 𝒢.mp hPN1_disj_D (𝒩 _ hy₁) ((neg_injective heq) ▸ hy₂)
  · rw [hlu_D, ← 𝔂, ← 𝔂, 𝖖 N₁ P₁, hPN1_un_D]
    ext z; simp only [𝒠, u, Units.val_neg, neg_mul]
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨(u₀ : ZMod k) * y, ⟨y, hy, rfl⟩, rfl⟩
  · intro B hB; rcases 𝕥.mp hB with ⟨C, hC, rfl⟩
    obtain ⟨hd, h1, h2⟩ := hDall_blks C hC
    rw [𝒦 _ neg_injective]
    refine ⟨by rw [hneg_smul]; exact hd.smul_unit, h1, h2⟩
  · have hDne : D ≠ [] := by simp [D, hDall_ne]
    refine ⟨hDne, ?_, ?_, ?_, ?_⟩
    · simp [D, 𝕼, 𝒦 _ neg_injective, hdf_c]
    · simp [D, 𝕩, 𝒦 _ neg_injective, hdl_c]
    · rw [hδ_eq_neg]; simp only [D, 𝕼, 𝕩, ← 𝔂, 𝒠]
      rintro ⟨y, hy, heq⟩; dsimp only [δ₁] at heq; exact hδ1_not_fl ((neg_injective heq) ▸ hy)
    · rw [hδ_eq_neg]; simp only [D, 𝕼, 𝕩, ← 𝔂]
      rw [show insert (-δ₁) ((D_all.head hDall_ne ∪ D_all.getLast hDall_ne).image (-·)) =
        (insert (∑ x ∈ listUnion D_all, x) (D_all.head hDall_ne ∪ D_all.getLast hDall_ne)).image (-·) by
        simp [δ₁], hneg_smul]
      exact hδ1_diss_fl.smul_unit
  · rw [hδ_eq_neg, hcenter_δ_neg]; dsimp only [δ₁]; omega
  · rw [hδ_eq_neg, hcenter_δ_neg]; dsimp only [δ₁]; have := abs_of_neg hδ1_neg; omega
  · intro y hy; rcases 𝒠.mp hy with ⟨x, hx, rfl⟩
    rw [hδ_eq_neg, hcenter_δ_neg]
    obtain ⟨hx_pos, hx_bd⟩ := hP1_bd x hx
    have hlt := hlt_of_bd x (by rw [abs_of_pos hx_pos]; exact hx_bd)
    rw [centerInt_neg_eq hlt]
    have := hδ1_notP x hx
    dsimp only [δ₁]; omega
  · intro hPne
    have hN1ne : N₁.Nonempty := by
      obtain ⟨z, hz⟩ := hPne; rcases 𝒠.mp hz with ⟨y, hy, rfl⟩; exact ⟨y, hy⟩
    rw [hδ_eq_neg, hcenter_δ_neg]
    have hsum_N : ∑ y ∈ N, centerInt k y = -(∑ x ∈ P₁, centerInt k x) := by
      rw [𝓑 (fun a _ b _ e => neg_injective e), ← 𝔈]
      refine 𝒼 rfl fun x hx => ?_
      obtain ⟨hx_pos, hx_bd⟩ := hP1_bd x hx
      exact centerInt_neg_eq (hlt_of_bd x (by rw [abs_of_pos hx_pos]; exact hx_bd))
    rw [hsum_N]
    have := hδ1_notSumP hN1ne
    dsimp only [δ₁]; omega

theorem structure_theorem {k m : ℕ} (hk : 2 ≤ k) (hm : 100 ≤ m)
    (A : Finset (ZMod k)) (h0 : (0 : ZMod k) ∉ A) (hAne : A.Nonempty)
    (hrect : (100 * (A.card + 1) * (400 * m + 2)) ^ (400 * m + 1) < k.minFac) :
    (∃ u : (ZMod k)ˣ, ∀ x ∈ A.image (fun y => (u : ZMod k) * y),
      |centerInt k x| * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ)) ∨
    (∃ (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (D : List (Finset (ZMod k))),
      let A' := A.image (fun y => (u : ZMod k) * y)
      let δ : ZMod k := ∑ x ∈ listUnion D, x
      D.Pairwise Disjoint ∧
      Disjoint P N ∧ Disjoint (P ∪ N) (listUnion D) ∧ P ∪ N ∪ listUnion D = A' ∧
      3 ≤ D.length ∧
      (∀ B ∈ D, IsDissociated B ∧ 2 * m ≤ B.card ∧ B.card ≤ 200 * m) ∧
      (∃ hDne : D ≠ [], (D.head hDne).card = 2 * m ∧ (D.getLast hDne).card = 2 * m ∧
        δ ∉ D.head hDne ∪ D.getLast hDne ∧
        IsDissociated (insert δ (D.head hDne ∪ D.getLast hDne))) ∧
      (∀ x ∈ P, 0 < centerInt k x ∧ centerInt k x * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ)) ∧
      (∀ y ∈ N, centerInt k y < 0 ∧ (-centerInt k y) * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ)) ∧
      0 < centerInt k δ ∧ 16 * centerInt k δ < (k : ℤ) ∧
      (∀ y ∈ N, centerInt k δ ≠ -centerInt k y) ∧
      (P.Nonempty → centerInt k δ ≠ -(∑ y ∈ N, centerInt k y))) := by
  have : NeZero k := ⟨by omega⟩
  let M : ℕ := 100 * (A.card + 1) * (400 * m + 2)
  have hM_pos : 0 < M := by positivity
  obtain ⟨blocks, R, hpw_blk, hblks, hdisj_R, hun_R, hdim_R, hR_ge⟩ :=
    peel_dissociated (show 0 < m by omega) A.card A (le_refl _)
  cases hblks_eq : blocks with
  | nil =>
    left
    have hRA : R = A := by rw [hblks_eq] at hun_R; simpa [listUnion] using hun_R
    subst hRA
    obtain ⟨D_max, hDsub, hDdiss, hDspan⟩ := exists_maximal_dissociated R
    have hDcard : D_max.card < 400 * m := hdim_R D_max hDsub hDdiss
    have hMpow : M ^ D_max.card < k.minFac := by
      have hM1 : 1 ≤ M := hM_pos
      calc M ^ D_max.card ≤ M ^ (400 * m + 1) := 𝔿 hM1 (by omega)
        _ < k.minFac := hrect
    have h2h : 2 * D_max.card < M := by
      dsimp only [M]; nlinarith
    obtain ⟨u, hu⟩ := rectify_of_max_dissociated hk hDspan hM_pos hMpow h2h
    refine ⟨u, fun x hx => ?_⟩
    rcases 𝒠.mp hx with ⟨y, hy, rfl⟩
    have h1 := hu y hy
    have hDle : (D_max.card : ℤ) ≤ (400 * m + 2 : ℤ) := by exact_mod_cast (show D_max.card ≤ 400 * m + 2 by omega)
    have hmul : |centerInt k ((u : ZMod k) * y)| * (100 * (R.card + 1 : ℤ)) * (400 * m + 2 : ℤ) ≤
        (k : ℤ) * (400 * m + 2 : ℤ) := by
      have hMz : (M : ℤ) = (100 * (R.card + 1 : ℤ)) * (400 * m + 2 : ℤ) := by dsimp only [M]; push_cast; ring
      have hk0 : (0 : ℤ) ≤ k := 𝔩 k
      rw [mul_assoc, ← hMz]
      calc |centerInt k ((u : ZMod k) * y)| * (M : ℤ)
          ≤ (D_max.card : ℤ) * (k : ℤ) := h1
        _ ≤ (400 * m + 2 : ℤ) * (k : ℤ) := mul_le_mul_of_nonneg_right hDle hk0
        _ = (k : ℤ) * (400 * m + 2 : ℤ) := mul_comm _ _
    exact le_of_mul_le_mul_right hmul (by omega : (0 : ℤ) < 400 * m + 2)
  | cons B₀ B_rest =>
    right
    rw [hblks_eq] at hpw_blk hblks hdisj_R hun_R hR_ge
    have hR_big : 200 * m ≤ R.card := hR_ge (by simp)
    let δ₀ : ZMod k := ∑ x ∈ listUnion (B₀ :: B_rest), x
    let E : Finset (ZMod k) := insert δ₀ R
    obtain ⟨D_E, hDE_sub, hDE_diss, hDE_span⟩ := exists_maximal_dissociated E
    have hDE_card : D_E.card ≤ 400 * m := by
      have her_sub : D_E.erase δ₀ ⊆ R := by
        intro x hx; rw [𝒾] at hx
        exact (𝒵.mp (hDE_sub hx.2)).resolve_left hx.1
      have her_lt : (D_E.erase δ₀).card < 400 * m :=
        hdim_R _ her_sub (hDE_diss.subset (𝔗 _ _))
      by_cases hmδ : δ₀ ∈ D_E
      · have := 𝓲 hmδ; omega
      · rw [𝓍 hmδ] at her_lt; omega
    have hMpow : M ^ D_E.card < k.minFac := by
      calc M ^ D_E.card ≤ M ^ (400 * m + 1) := 𝔿 hM_pos (by omega)
        _ < k.minFac := hrect
    have h2h : 2 * D_E.card < M := by dsimp only [M]; nlinarith
    obtain ⟨u_raw, hu_raw⟩ := rectify_of_max_dissociated hk hDE_span hM_pos hMpow h2h
    have hu_bd : ∀ b ∈ E, |centerInt k ((u_raw : ZMod k) * b)| * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) := by
      intro b hb
      have h1 := hu_raw b hb
      have hDle : (D_E.card : ℤ) ≤ (400 * m + 2 : ℤ) := by exact_mod_cast (show D_E.card ≤ 400 * m + 2 by omega)
      have hMz : (M : ℤ) = (100 * (A.card + 1 : ℤ)) * (400 * m + 2 : ℤ) := by dsimp only [M]; push_cast; ring
      have hk0 : (0 : ℤ) ≤ k := 𝔩 k
      have hmul : |centerInt k ((u_raw : ZMod k) * b)| * (100 * (A.card + 1 : ℤ)) * (400 * m + 2 : ℤ) ≤
          (k : ℤ) * (400 * m + 2 : ℤ) := by
        rw [mul_assoc, ← hMz]
        calc |centerInt k ((u_raw : ZMod k) * b)| * (M : ℤ)
            ≤ (D_E.card : ℤ) * (k : ℤ) := h1
          _ ≤ (400 * m + 2 : ℤ) * (k : ℤ) := mul_le_mul_of_nonneg_right hDle hk0
          _ = (k : ℤ) * (400 * m + 2 : ℤ) := mul_comm _ _
      exact le_of_mul_le_mul_right hmul (by omega : (0 : ℤ) < 400 * m + 2)
    let R_raw := R.image fun y => (u_raw : ZMod k) * y
    let P_raw := R_raw.filter fun x => 0 < centerInt k x
    let N_raw := R_raw.filter fun x => centerInt k x < 0
    let u₀ : (ZMod k)ˣ := if P_raw.card < N_raw.card then -u_raw else u_raw
    have hu₀_bd : ∀ b ∈ E, |centerInt k ((u₀ : ZMod k) * b)| * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) := by
      intro b hb
      dsimp only [u₀]
      split_ifs
      · have h1 := hu_bd b hb
        have hlt : 2 * |centerInt k ((u_raw : ZMod k) * b)| < (k : ℤ) := by
          have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
          have hA1 : (2 : ℤ) ≤ A.card + 1 := by exact_mod_cast (show 2 ≤ A.card + 1 by have := hAne.card_pos; omega)
          nlinarith
        have hneg : ((-u_raw : (ZMod k)ˣ) : ZMod k) * b = -((u_raw : ZMod k) * b) := by
          simp [Units.val_neg]
        rw [hneg, centerInt_neg_eq hlt, abs_neg]
        exact h1
      · exact hu_bd b hb
    have hu₀_inj : 𝓀 (fun y : ZMod k => (u₀ : ZMod k) * y) := u₀.mulLeft.injective
    let B₀' := B₀.image fun y => (u₀ : ZMod k) * y
    let B_rest' := B_rest.map fun B => B.image fun y => (u₀ : ZMod k) * y
    let R' := R.image fun y => (u₀ : ZMod k) * y
    let δ₀' : ZMod k := (u₀ : ZMod k) * δ₀
    let P₀ := R'.filter fun x => 0 < centerInt k x
    let N₀ := R'.filter fun x => centerInt k x < 0
    have h0_notR' : (0 : ZMod k) ∉ R' := by
      intro hm; rcases 𝒠.mp hm with ⟨y, hyR, hy0⟩
      have hyA : y ∈ A := hun_R ▸ 𝒩 _ hyR
      have hy_eq : y = 0 := hu₀_inj (by simpa using hy0)
      exact h0 (hy_eq ▸ hyA)
    have hPN₀_un : P₀ ∪ N₀ = R' := by
      ext x; simp only [P₀, N₀, 𝒸, 𝒜]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hne : centerInt k x ≠ 0 := centerInt_ne_zero fun h => h0_notR' (h ▸ hx)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl ⟨hx, h⟩
    have hPN₀_disj : Disjoint P₀ N₀ := by
      rw [𝓘]; intro x _ h1 h2; omega
    have hP₀_ge_N₀ : N₀.card ≤ P₀.card := by
      dsimp only [P₀, N₀, R', u₀]
      split_ifs with hlt
      ·
        have hswap1 : (R.image fun y => ((-u_raw : (ZMod k)ˣ) : ZMod k) * y).filter (fun x => 0 < centerInt k x) =
            N_raw.image (-·) := by
          ext z; simp only [𝒜, 𝒠, N_raw, R_raw, Units.val_neg, neg_mul]
          constructor
          · rintro ⟨⟨y, hyR, rfl⟩, hpos⟩
            refine ⟨(u_raw : ZMod k) * y, ⟨⟨y, hyR, rfl⟩, ?_⟩, rfl⟩
            have h1 := hu_bd y (𝓎 hyR)
            have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
            have hA1 : (2 : ℤ) ≤ A.card + 1 := by exact_mod_cast (show 2 ≤ A.card + 1 by have := hAne.card_pos; omega)
            rw [centerInt_neg_eq (by nlinarith)] at hpos; omega
          · rintro ⟨w, ⟨⟨y, hyR, rfl⟩, hneg⟩, rfl⟩
            refine ⟨⟨y, hyR, rfl⟩, ?_⟩
            have h1 := hu_bd y (𝓎 hyR)
            have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
            have hA1 : (2 : ℤ) ≤ A.card + 1 := by exact_mod_cast (show 2 ≤ A.card + 1 by have := hAne.card_pos; omega)
            rw [centerInt_neg_eq (by nlinarith)]; omega
        have hswap2 : (R.image fun y => ((-u_raw : (ZMod k)ˣ) : ZMod k) * y).filter (fun x => centerInt k x < 0) =
            P_raw.image (-·) := by
          ext z; simp only [𝒜, 𝒠, P_raw, R_raw, Units.val_neg, neg_mul]
          constructor
          · rintro ⟨⟨y, hyR, rfl⟩, hneg⟩
            refine ⟨(u_raw : ZMod k) * y, ⟨⟨y, hyR, rfl⟩, ?_⟩, rfl⟩
            have h1 := hu_bd y (𝓎 hyR)
            have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
            have hA1 : (2 : ℤ) ≤ A.card + 1 := by exact_mod_cast (show 2 ≤ A.card + 1 by have := hAne.card_pos; omega)
            rw [centerInt_neg_eq (by nlinarith)] at hneg; omega
          · rintro ⟨w, ⟨⟨y, hyR, rfl⟩, hpos⟩, rfl⟩
            refine ⟨⟨y, hyR, rfl⟩, ?_⟩
            have h1 := hu_bd y (𝓎 hyR)
            have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
            have hA1 : (2 : ℤ) ≤ A.card + 1 := by exact_mod_cast (show 2 ≤ A.card + 1 by have := hAne.card_pos; omega)
            rw [centerInt_neg_eq (by nlinarith)]; omega
        rw [hswap1, hswap2, 𝒦 _ neg_injective, 𝒦 _ neg_injective]
        omega
      · exact Ć hlt
    have hR'_card : R'.card = R.card := 𝒦 _ hu₀_inj
    have hPN₀_sum : P₀.card + N₀.card = R.card := by
      rw [← 𝓪 hPN₀_disj, hPN₀_un, hR'_card]
    have hR_le_A : R.card ≤ A.card := 𝒤 (hun_R ▸ 𝒻)
    have hP₀_big : 100 * m ≤ P₀.card := by omega
    obtain ⟨xs, hxs_nd, hxs_len, hxs_sub, hP1_ne, hδ1_ne0, hδ1_small,
      hδ1_notP, hδ1_notN, hδ1_notSumN, hδ1_notSumP⟩ :=
      choose_absorption hk hm P₀ N₀ δ₀' hPN₀_disj (by omega) hP₀_big hP₀_ge_N₀
        (fun x hx => (𝒜.mp hx).2) (fun y hy => (𝒜.mp hy).2)
        (fun x hx => by
          rcases 𝒠.mp (𝒜.mp hx).1 with ⟨y, hyR, rfl⟩
          exact hu₀_bd y (𝓎 hyR))
        (fun y hy => by
          rcases 𝒠.mp (𝒜.mp hy).1 with ⟨z, hzR, rfl⟩
          exact hu₀_bd z (𝓎 hzR))
        (hu₀_bd δ₀ (𝔫 _ _))
    have hB0'_card : B₀'.card = 20 * (10 * m) := by
      rw [𝒦 _ hu₀_inj, (hblks B₀ (by simp)).2]; omega
    obtain ⟨parts, hparts_len, hparts_pw, hparts_cards, hparts_lu⟩ :=
      partition_into_equal_parts 20 (10 * m) B₀' hB0'_card
    have hB0'_diss : IsDissociated B₀' := (hblks B₀ (by simp)).1.smul_unit
    have hxs_ne0 : ∀ x ∈ xs, x ≠ 0 := by
      intro x hx h0x
      have hxR' : x ∈ R' := hPN₀_un ▸ hxs_sub (𝒬.mpr hx)
      exact h0_notR' (h0x ▸ hxR')
    have hxs_not_B0' : ∀ x ∈ xs, x ∉ listUnion parts := by
      intro x hx hmem
      rw [hparts_lu] at hmem
      have hxR' : x ∈ R' := hPN₀_un ▸ hxs_sub (𝒬.mpr hx)
      rcases 𝒠.mp hxR' with ⟨y₁, hy₁R, heq1⟩
      rcases 𝒠.mp hmem with ⟨y₂, hy₂B, heq2⟩
      have hy_eq : y₁ = y₂ := hu₀_inj (heq1.trans heq2.symm)
      exact 𝒢.mp hdisj_R hy₁R (by rw [hy_eq]; exact subset_listUnion (by simp) hy₂B)
    obtain ⟨used, unused, hused_len, hunused_len, hpw_uu, hused_spec, hunused_spec, hunused_diss, hlu_uu⟩ :=
      absorb_list xs parts hxs_nd hxs_ne0 hxs_not_B0' (by omega) hparts_pw (hparts_lu.symm ▸ hB0'_diss)
    let δ₁ : ZMod k := δ₀' + ∑ x ∈ xs.toFinset, x
    have hδ1_ne0_zmod : δ₁ ≠ 0 := fun h => hδ1_ne0 (by change centerInt k δ₁ = 0; rw [h]; simp [centerInt])
    obtain ⟨D_first, D_last, mids, hdf_c, hdl_c, hmids_spec, hmids_len, hpw_carve, hlu_carve, hδ1_not_fl, hδ1_diss_fl⟩ :=
      carve_endpoints (show 0 < m by omega) (by omega : 3 ≤ unused.length)
        (𝓚.mp hpw_uu).2.1
        (fun Q hQ => hparts_cards Q (hunused_spec Q hQ))
        hunused_diss hδ1_ne0_zmod
    let D_all : List (Finset (ZMod k)) := (D_first :: (mids ++ used ++ B_rest')) ++ [D_last]
    let P₁ := P₀ \ xs.toFinset
    let N₁ := N₀ \ xs.toFinset
    have hlu_Brest' : listUnion B_rest' = (listUnion B_rest).image (fun y => (u₀ : ZMod k) * y) := by
      ext z; simp only [mem_listUnion, 𝒠, B_rest', 𝕥]
      constructor
      · rintro ⟨C, ⟨B, hB, rfl⟩, hz⟩
        rcases 𝒠.mp hz with ⟨y, hyB, rfl⟩
        exact ⟨y, ⟨B, hB, hyB⟩, rfl⟩
      · rintro ⟨y, ⟨B, hB, hyB⟩, rfl⟩
        exact ⟨B.image fun y => (u₀ : ZMod k) * y, ⟨B, hB, rfl⟩, 𝒰 _ hyB⟩
    have hlu_Dall : listUnion D_all = xs.toFinset ∪ B₀' ∪ listUnion B_rest' := by
      have hc : D_first ∪ listUnion mids ∪ D_last = listUnion unused := by
        simpa [𝓱, listUnion_cons, listUnion_append, listUnion_nil, 𝕜, 𝕝] using hlu_carve
      have hu : listUnion used ∪ listUnion unused = xs.toFinset ∪ B₀' := by
        simpa [listUnion_append, hparts_lu] using hlu_uu
      calc listUnion D_all
          = D_first ∪ (listUnion mids ∪ listUnion used ∪ listUnion B_rest') ∪ D_last := by
              simp only [D_all, 𝓱, listUnion_cons, listUnion_append, listUnion_nil, 𝕜]
              ac_rfl
        _ = (listUnion used ∪ (D_first ∪ listUnion mids ∪ D_last)) ∪ listUnion B_rest' := by ac_rfl
        _ = (listUnion used ∪ listUnion unused) ∪ listUnion B_rest' := by rw [hc]
        _ = xs.toFinset ∪ B₀' ∪ listUnion B_rest' := by rw [hu]
    have hlu_B0_Brest_disj : Disjoint (xs.toFinset ∪ B₀') (listUnion B_rest') := by
      rw [hlu_Brest', 𝕆]
      constructor
      · rw [𝒢]
        intro z hz1 hz2
        have hzR' : z ∈ R' := hPN₀_un ▸ hxs_sub hz1
        rcases 𝒠.mp hzR' with ⟨y₁, hy₁R, heq1⟩
        rcases 𝒠.mp hz2 with ⟨y₂, hy₂B, heq2⟩
        have hy_eq : y₁ = y₂ := hu₀_inj (heq1.trans heq2.symm)
        exact 𝒢.mp hdisj_R hy₁R (by rw [hy_eq, listUnion_cons]; exact 𝒶 _ hy₂B)
      · rw [𝒢]
        intro z hz1 hz2
        rcases 𝒠.mp hz1 with ⟨y₁, hy₁B0, heq1⟩
        rcases 𝒠.mp hz2 with ⟨y₂, hy₂Br, heq2⟩
        have hy_eq : y₁ = y₂ := hu₀_inj (heq1.trans heq2.symm)
        have hdisj0 := disjoint_listUnion_right.mpr (𝒭.mp hpw_blk).1
        exact 𝒢.mp hdisj0 hy₁B0 (hy_eq ▸ hy₂Br)
    have hxs_disj_B0' : Disjoint xs.toFinset B₀' := by
      rw [𝒢]; intro z hz
      rw [← hparts_lu]; exact hxs_not_B0' z (𝒬.mp hz)
    have hsum_Dall : ∑ x ∈ listUnion D_all, x = δ₁ := by
      rw [hlu_Dall, 𝓖 hlu_B0_Brest_disj, 𝓖 hxs_disj_B0']
      have hB_un : B₀' ∪ listUnion B_rest' = (listUnion (B₀ :: B_rest)).image (fun y => (u₀ : ZMod k) * y) := by
        rw [listUnion_cons, 𝔂, hlu_Brest']
      have hB_disj : Disjoint B₀' (listUnion B_rest') := 𝒹 𝓔 hlu_B0_Brest_disj
      have hsum_B : ∑ x ∈ B₀', x + ∑ x ∈ listUnion B_rest', x = δ₀' := by
        rw [← 𝓖 hB_disj, hB_un, 𝓑 (fun a _ b _ e => hu₀_inj e), ← 𝔘]
      dsimp only [δ₁]; rw [← hsum_B]; abel
    have hpw_Dall : D_all.Pairwise Disjoint := by
      have hpw_c1 := 𝒭.mp hpw_carve
      have hpw_ca := 𝓚.mp hpw_c1.2
      have hpw_u := (𝓚.mp hpw_uu).1
      have hpw_Br : B_rest'.Pairwise Disjoint := by
        have hpw_br0 := (𝒭.mp hpw_blk).2
        rw [𝖟]
        exact hpw_br0.imp fun {a b} hab => by
          rw [𝒢]; intro z hz1 hz2
          rcases 𝒠.mp hz1 with ⟨y₁, hy₁, heq1⟩
          rcases 𝒠.mp hz2 with ⟨y₂, hy₂, heq2⟩
          exact 𝒢.mp hab hy₁ ((hu₀_inj (heq1.trans heq2.symm)) ▸ hy₂)
      have hcarve_sub_un : ∀ B ∈ D_first :: mids ++ [D_last], B ⊆ listUnion unused := fun B hB =>
        hlu_carve ▸ subset_listUnion hB
      have hused_disj_un : ∀ U ∈ used, ∀ V, V ⊆ listUnion unused → Disjoint U V := by
        intro U hU V hV
        have h1 : Disjoint U (listUnion unused) :=
          disjoint_listUnion_right.mpr fun Q hQ => (𝓚.mp hpw_uu).2.2 U hU Q hQ
        exact 𝓋 hV h1
      have hBr_disj_xsB0 : ∀ W ∈ B_rest', ∀ V, V ⊆ xs.toFinset ∪ B₀' → Disjoint V W := by
        intro W hW V hV
        exact 𝒹 hV (𝓋 (subset_listUnion hW) hlu_B0_Brest_disj)
      have hsub_xsB0_un : listUnion unused ⊆ xs.toFinset ∪ B₀' := by
        rw [← hparts_lu, ← hlu_uu, listUnion_append]; exact 𝓔
      have hsub_xsB0_used : ∀ U ∈ used, U ⊆ xs.toFinset ∪ B₀' := fun U hU => by
        rw [← hparts_lu, ← hlu_uu, listUnion_append]
        exact Subset.trans (subset_listUnion hU) 𝒻
      dsimp only [D_all]
      rw [𝓱, 𝒭]
      refine ⟨fun B hB => ?_, ?_⟩
      · rcases 𝓙.mp hB with hB1 | hBl
        · rcases 𝓙.mp hB1 with hB2 | hBr
          · rcases 𝓙.mp hB2 with hBm | hBu
            · exact hpw_c1.1 B (by simp [hBm])
            · exact (hused_disj_un B hBu D_first (hcarve_sub_un D_first (by simp))).symm
          · exact hBr_disj_xsB0 B hBr D_first (Subset.trans (hcarve_sub_un D_first (by simp)) hsub_xsB0_un)
        · rw [𝓮] at hBl; rw [hBl]; exact hpw_c1.1 D_last (by simp)
      · rw [𝓚]
        refine ⟨?_, 𝖂 _ _, fun a ha b hb => ?_⟩
        · rw [𝓚]
          refine ⟨?_, hpw_Br, fun a ha b hb => ?_⟩
          · rw [𝓚]
            refine ⟨hpw_ca.1, hpw_u, fun a ha b hb =>
              (hused_disj_un b hb a (hcarve_sub_un a (by simp [ha]))).symm⟩
          · rcases 𝓙.mp ha with ham | hau
            · exact hBr_disj_xsB0 b hb a (Subset.trans (hcarve_sub_un a (by simp [ham])) hsub_xsB0_un)
            · exact hBr_disj_xsB0 b hb a (hsub_xsB0_used a hau)
        · rw [𝓮] at hb; rw [hb]
          rcases 𝓙.mp ha with ha1 | haBr
          · rcases 𝓙.mp ha1 with ham | hau
            · exact hpw_ca.2.2 a ham D_last (by simp)
            · exact hused_disj_un a hau D_last (hcarve_sub_un D_last (by simp))
          · exact (hBr_disj_xsB0 a haBr D_last (Subset.trans (hcarve_sub_un D_last (by simp)) hsub_xsB0_un)).symm
    have hDall_blks : ∀ B ∈ D_all, IsDissociated B ∧ 2 * m ≤ B.card ∧ B.card ≤ 200 * m := by
      intro B hB
      dsimp only [D_all] at hB
      rw [𝓱, 𝓄] at hB
      rcases hB with rfl | hB
      · exact ⟨hδ1_diss_fl.subset (Subset.trans 𝒻 (𝕗 _ _)), by omega, by omega⟩
      · rcases 𝓙.mp hB with hB | hBl
        · rcases 𝓙.mp hB with hB | hBr
          · rcases 𝓙.mp hB with hBm | hBu
            · obtain ⟨hd, h1, h2⟩ := hmids_spec B hBm; exact ⟨hd, h1, by omega⟩
            · obtain ⟨hd, Q, hQp, x, hx, rfl⟩ := hused_spec B hBu
              have hQc : Q.card = 10 * m := hparts_cards Q hQp
              have hxnotQ : x ∉ Q := fun hxm => hxs_not_B0' x hx (subset_listUnion hQp hxm)
              rw [𝕬 hxnotQ, hQc]
              exact ⟨hd, by omega, by omega⟩
          · rcases 𝕥.mp hBr with ⟨C, hC, rfl⟩
            obtain ⟨hd, hCc⟩ := hblks C (by simp [hC])
            rw [𝒦 _ hu₀_inj, hCc]
            exact ⟨hd.smul_unit, by omega, by omega⟩
        · rw [𝓮] at hBl; subst hBl
          exact ⟨hδ1_diss_fl.subset (Subset.trans 𝓔 (𝕗 _ _)), by omega, by omega⟩
    have hPN1_disj : Disjoint P₁ N₁ := 𝒹 𝔡 (𝓋 𝔡 hPN₀_disj)
    have hPN1_disj_D : Disjoint (P₁ ∪ N₁) (listUnion D_all) := by
      rw [hlu_Dall, 𝒢]
      intro z hz1 hz2
      have hz_notxs : z ∉ xs.toFinset := by
        rcases 𝒸.mp hz1 with h | h <;> exact (𝓂.mp h).2
      have hzR' : z ∈ R' := hPN₀_un ▸ (by
        rcases 𝒸.mp hz1 with h | h
        · exact 𝒩 _ (𝓂.mp h).1
        · exact 𝒶 _ (𝓂.mp h).1)
      rcases 𝒠.mp hzR' with ⟨y₁, hy₁R, heq1⟩
      have hzB : z ∈ (listUnion (B₀ :: B_rest)).image (fun y => (u₀ : ZMod k) * y) := by
        rw [listUnion_cons, 𝔂, ← hlu_Brest']
        rcases 𝒸.mp hz2 with h2a | h2b
        · rcases 𝒸.mp h2a with hxs | hB0
          · exact (hz_notxs hxs).elim
          · exact 𝒩 _ hB0
        · exact 𝒶 _ h2b
      rcases 𝒠.mp hzB with ⟨y₂, hy₂B, heq2⟩
      exact 𝒢.mp hdisj_R hy₁R ((hu₀_inj (heq1.trans heq2.symm)) ▸ hy₂B)
    have hPN1_un_D : P₁ ∪ N₁ ∪ listUnion D_all = A.image (fun y => (u₀ : ZMod k) * y) := by
      rw [hlu_Dall, ← hun_R, 𝔂, listUnion_cons, 𝔂, ← hlu_Brest']
      have hPN_eq : P₁ ∪ N₁ = R' \ xs.toFinset := by
        rw [← hPN₀_un]; ext z; simp only [P₁, N₁, 𝒸, 𝓂]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
      have hxs_R' : xs.toFinset ⊆ R' := hPN₀_un ▸ hxs_sub
      rw [hPN_eq]
      calc (R' \ xs.toFinset) ∪ (xs.toFinset ∪ B₀' ∪ listUnion B_rest')
          = ((R' \ xs.toFinset) ∪ xs.toFinset) ∪ (B₀' ∪ listUnion B_rest') := by ac_rfl
        _ = R' ∪ (B₀' ∪ listUnion B_rest') := by rw [Ğ hxs_R']
    have hDall_len : 3 ≤ D_all.length := by simp [D_all]; omega
    have hDall_ne : D_all ≠ [] := by intro h; simp [h] at hDall_len
    have hDall_head : D_all.head hDall_ne = D_first := by simp [D_all]
    have hDall_last : D_all.getLast hDall_ne = D_last := by simp [D_all]
    have hP1_bd : ∀ x ∈ P₁, 0 < centerInt k x ∧ centerInt k x * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) := by
      intro x hx
      have hxP0 : x ∈ P₀ := (𝓂.mp hx).1
      have hpos : 0 < centerInt k x := (𝒜.mp hxP0).2
      rcases 𝒠.mp (𝒜.mp hxP0).1 with ⟨w, hwR, rfl⟩
      have hbd := hu₀_bd w (𝓎 hwR)
      rw [abs_of_pos hpos] at hbd
      exact ⟨hpos, hbd⟩
    have hN1_bd : ∀ y ∈ N₁, centerInt k y < 0 ∧ (-centerInt k y) * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ) := by
      intro y hy
      have hyN0 : y ∈ N₀ := (𝓂.mp hy).1
      have hneg : centerInt k y < 0 := (𝒜.mp hyN0).2
      rcases 𝒠.mp (𝒜.mp hyN0).1 with ⟨w, hwR, rfl⟩
      have hbd := hu₀_bd w (𝓎 hwR)
      rw [abs_of_neg hneg] at hbd
      exact ⟨hneg, hbd⟩
    rcases lt_or_gt_of_ne hδ1_ne0 with hδ_neg | hδ_pos
    · exact negate_structure_decomp hk A hAne u₀ P₁ N₁ D_all hpw_Dall hPN1_disj hPN1_disj_D hPN1_un_D
        hDall_len hDall_blks hDall_ne (by rw [hDall_head]; exact hdf_c) (by rw [hDall_last]; exact hdl_c)
        (by rw [hsum_Dall, hDall_head, hDall_last]; exact hδ1_not_fl)
        (by rw [hsum_Dall, hDall_head, hDall_last]; exact hδ1_diss_fl)
        hP1_bd hN1_bd (by rw [hsum_Dall]; exact hδ_neg) (by rw [hsum_Dall]; exact hδ1_small)
        (by rw [hsum_Dall]; exact hδ1_notP) (by rw [hsum_Dall]; exact hδ1_notSumP)
    · exact ⟨u₀, P₁, N₁, D_all, hpw_Dall, hPN1_disj, hPN1_disj_D, hPN1_un_D, hDall_len, hDall_blks,
        ⟨hDall_ne, by rw [hDall_head]; exact hdf_c, by rw [hDall_last]; exact hdl_c,
          by rw [hsum_Dall, hDall_head, hDall_last]; exact hδ1_not_fl,
          by rw [hsum_Dall, hDall_head, hDall_last]; exact hδ1_diss_fl⟩,
        hP1_bd, hN1_bd, by rw [hsum_Dall]; exact hδ_pos,
        by rw [hsum_Dall]; dsimp only [δ₁] at hδ_pos ⊢; have := abs_of_pos hδ_pos; omega,
        by rw [hsum_Dall]; exact hδ1_notN,
        by rw [hsum_Dall]; exact hδ1_notSumN⟩



lemma greedy_zero_delta :
    ∀ (sz : ℕ) (P N : Finset ℤ), P.card + N.card = sz →
      (∀ x ∈ P, 0 < x) → (∀ y ∈ N, y < 0) →
      ∃ (p n : List ℤ), p.Nodup ∧ p.toFinset = P ∧ n.Nodup ∧ n.toFinset = N ∧
        ∀ a b : ℕ, a ≤ p.length → b ≤ n.length →
          (a ≠ 0 ∨ b ≠ 0) → (a ≠ p.length ∨ b ≠ n.length) →
          (p.take a).sum + (n.take b).sum ≠ 0 := by
  intro sz
  induction sz with
  | zero =>
    intro P N hsz _ _
    have hP : P = ∅ := 𝓳.mp (by omega)
    have hN : N = ∅ := 𝓳.mp (by omega)
    subst hP; subst hN
    refine ⟨[], [], 𝔭, rfl, 𝔭, rfl, ?_⟩
    intro a b ha hb hne _
    simp at ha hb; omega
  | succ k ih =>
    intro P N hsz hPpos hNneg
    have hsum_pos : ∀ (l : List ℤ), (∀ x ∈ l, 0 < x) → ∀ a < l.length, (l.take a).sum < l.sum := by
      intro l hl a ha
      have hsp : l = l.take a ++ l.drop a := (𝔎 a l).symm
      have hsum_eq : l.sum = (l.take a).sum + (l.drop a).sum := by
        conv_lhs => rw [hsp]
        exact 𝓯
      have hne : l.drop a ≠ [] := by simp; omega
      have hdrop_pos : 0 < (l.drop a).sum := by
        cases hd : l.drop a with
        | nil => exact (hne hd).elim
        | cons z zs =>
          simp only [𝔜]
          have hz : 0 < z := hl z (by rw [hsp]; simp [hd])
          have hzs : 0 ≤ zs.sum := 𝕓 fun w hw => le_of_lt (hl w (by rw [hsp]; simp [hd, hw]))
          omega
      omega
    have hneg_sum_le : ∀ (m : List ℤ), (∀ w ∈ m, w < 0) → m.sum ≤ 0 := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons u us ih =>
        intro hm
        simp only [𝔜]
        have hu : u < 0 := hm u (by simp)
        have hus : us.sum ≤ 0 := ih fun w hw => hm w (by simp [hw])
        omega
    have hsum_neg : ∀ (l : List ℤ), (∀ x ∈ l, x < 0) → ∀ b < l.length, l.sum < (l.take b).sum := by
      intro l hl b hb
      have hsp : l = l.take b ++ l.drop b := (𝔎 b l).symm
      have hsum_eq : l.sum = (l.take b).sum + (l.drop b).sum := by
        conv_lhs => rw [hsp]
        exact 𝓯
      have hne : l.drop b ≠ [] := by simp; omega
      have hdrop_neg : (l.drop b).sum < 0 := by
        cases hd : l.drop b with
        | nil => exact (hne hd).elim
        | cons z zs =>
          simp only [𝔜]
          have hz : z < 0 := hl z (by rw [hsp]; simp [hd])
          have hzs : zs.sum ≤ 0 := hneg_sum_le zs fun w hw => hl w (by rw [hsp]; simp [hd, hw])
          omega
      omega
    let π := ∑ x ∈ P, x
    let ν := ∑ y ∈ N, y
    by_cases hbranch : 0 ≤ π + ν ∧ P.Nonempty
    · rcases hbranch with ⟨hge, hPne⟩
      by_cases hbase : P.card = 1 ∧ N = ∅
      · obtain ⟨x, rfl⟩ := 𝔋.mp hbase.1
        rw [hbase.2]
        refine ⟨[x], [], by simp, by simp, 𝔭, rfl, ?_⟩
        intro a b ha hb h0 hfull
        simp at ha hb hfull; omega
      · have hex : (P.erase (π + ν)).Nonempty := by
          by_cases hP1 : P.card = 1
          · obtain ⟨x, rfl⟩ := 𝔋.mp hP1
            have hNne : N.Nonempty := by
              rw [𝓸]; intro h; exact hbase ⟨rfl, h⟩
            have hν_neg : ν < 0 := 𝕳 (fun y hy => hNneg y hy) hNne
            have hne : x ≠ π + ν := by
              have : π = x := by simp [π]
              omega
            exact ⟨x, 𝒾.mpr ⟨hne, 𝓿 x⟩⟩
          · have h2 : 2 ≤ P.card := by have := hPne.card_pos; omega
            rw [← 𝓗]
            have := į (s := P) (a := π + ν)
            by_cases hm : π + ν ∈ P
            · rw [𝒿 hm]; omega
            · rw [𝓍 hm]; omega
        obtain ⟨x, hx⟩ := hex
        rw [𝒾] at hx
        rcases hx with ⟨hx_ne, hxP⟩
        have hcard_er : (P.erase x).card + N.card = k := by
          have := hPne.card_pos
          rw [𝒿 hxP]; omega
        obtain ⟨p', n', hp'nd, hp'fs, hn'nd, hn'fs, hvalid'⟩ :=
          ih (P.erase x) N hcard_er (fun z hz => hPpos z (𝓻 hz)) hNneg
        have hx_not_p' : x ∉ p' := by
          intro hm; have : x ∈ p'.toFinset := 𝒬.mpr hm
          rw [hp'fs] at this; exact (𝕀 x P) this
        have hp'len : p'.length = (P.erase x).card := by
          rw [← hp'fs, 𝒲 hp'nd]
        have hn'len : n'.length = N.card := by
          rw [← hn'fs, 𝒲 hn'nd]
        have hp'sum : p'.sum = π - x := by
          have h1 : p'.sum = ∑ z ∈ P.erase x, z := by
            rw [← hp'fs, 𝓶 _ hp'nd]; simp
          have h2 := 𝓓 P (fun z => z) hxP
          dsimp only [π]; linarith
        have hn'sum : n'.sum = ν := by
          dsimp only [ν]; rw [← hn'fs, 𝓶 _ hn'nd]; simp
        refine ⟨p' ++ [x], n', ?_, ?_, hn'nd, hn'fs, ?_⟩
        · rw [𝔮]; exact ⟨hp'nd, 𝔹 x, fun a ha b hb => by
            simp only [𝓮] at hb; subst hb; exact fun h => hx_not_p' (h ▸ ha)⟩
        · simp [hp'fs, 𝕂 hxP]
        · intro a b ha hb h0 hfull
          simp only [𝕈, 𝔴] at ha hfull
          by_cases ha_top : a = p'.length + 1
          · subst ha_top
            have hb_lt : b < n'.length := by omega
            have htake : (p' ++ [x]).take (p'.length + 1) = p' ++ [x] := 𝔰 (by simp)
            rw [htake, 𝓯, 𝔙, hp'sum]
            have hlt := hsum_neg n' (fun y hy => hNneg y (hn'fs ▸ 𝒬.mpr hy)) b hb_lt
            rw [hn'sum] at hlt
            omega
          · have ha_le : a ≤ p'.length := by omega
            rw [𝓷 ha_le]
            by_cases htop' : a = p'.length ∧ b = n'.length
            · rw [htop'.1, htop'.2, 𝓼, 𝓼, hp'sum, hn'sum]
              omega
            · have hne' : a ≠ p'.length ∨ b ≠ n'.length := by tauto
              exact hvalid' a b ha_le hb h0 hne'
    · have hNne : N.Nonempty := by
        by_contra hNe
        rw [𝔓] at hNe
        have hPne : P.Nonempty := 𝓗.mp (by rw [hNe, 𝕊] at hsz; omega)
        have hπ : 0 ≤ π := 𝕣 fun x hx => le_of_lt (hPpos x hx)
        have hν : ν = 0 := by simp [ν, hNe]
        exact hbranch ⟨by omega, hPne⟩
      by_cases hbase : N.card = 1 ∧ P = ∅
      · obtain ⟨y, rfl⟩ := 𝔋.mp hbase.1
        rw [hbase.2]
        refine ⟨[], [y], 𝔭, rfl, by simp, by simp, ?_⟩
        intro a b ha hb h0 hfull
        simp at ha hb hfull; omega
      · have hcond : P = ∅ ∨ π + ν < 0 := by
          by_cases hPe : P = ∅
          · exact Or.inl hPe
          · right
            have hPne : P.Nonempty := 𝓸.mpr hPe
            by_contra hge; push Not at hge; exact hbranch ⟨hge, hPne⟩
        have hex : (N.erase (π + ν)).Nonempty := by
          by_cases hN1 : N.card = 1
          · obtain ⟨y, rfl⟩ := 𝔋.mp hN1
            have hPne : P.Nonempty := by
              rw [𝓸]; intro h; exact hbase ⟨rfl, h⟩
            have hπ_pos : 0 < π := 𝕲 (fun x hx => hPpos x hx) hPne
            have hne : y ≠ π + ν := by
              have : ν = y := by simp [ν]
              omega
            exact ⟨y, 𝒾.mpr ⟨hne, 𝓿 y⟩⟩
          · have h2 : 2 ≤ N.card := by have := hNne.card_pos; omega
            rw [← 𝓗]
            by_cases hm : π + ν ∈ N
            · rw [𝒿 hm]; omega
            · rw [𝓍 hm]; omega
        obtain ⟨y, hy⟩ := hex
        rw [𝒾] at hy
        rcases hy with ⟨hy_ne, hyN⟩
        have hcard_er : P.card + (N.erase y).card = k := by
          have := hNne.card_pos
          rw [𝒿 hyN]; omega
        obtain ⟨p', n', hp'nd, hp'fs, hn'nd, hn'fs, hvalid'⟩ :=
          ih P (N.erase y) hcard_er hPpos (fun z hz => hNneg z (𝓻 hz))
        have hy_not_n' : y ∉ n' := by
          intro hm; have : y ∈ n'.toFinset := 𝒬.mpr hm
          rw [hn'fs] at this; exact (𝕀 y N) this
        have hp'sum : p'.sum = π := by
          dsimp only [π]; rw [← hp'fs, 𝓶 _ hp'nd]; simp
        have hn'sum : n'.sum = ν - y := by
          have h1 : n'.sum = ∑ z ∈ N.erase y, z := by rw [← hn'fs, 𝓶 _ hn'nd]; simp
          have h2 := 𝓓 N (fun z => z) hyN
          dsimp only [ν]; linarith
        refine ⟨p', n' ++ [y], hp'nd, hp'fs, ?_, ?_, ?_⟩
        · rw [𝔮]; exact ⟨hn'nd, 𝔹 y, fun a ha b hb => by
            simp only [𝓮] at hb; subst hb; exact fun h => hy_not_n' (h ▸ ha)⟩
        · simp [hn'fs, 𝕂 hyN]
        · intro a b ha hb h0 hfull
          simp only [𝕈, 𝔴] at hb hfull
          by_cases hb_top : b = n'.length + 1
          · subst hb_top
            have ha_lt : a < p'.length := by omega
            rcases hcond with hPe | hlt_sum
            · exfalso
              have hp'0 : p'.length = 0 := by
                have := 𝒲 hp'nd; rw [hp'fs, hPe] at this; simp at this; exact this.symm
              omega
            · have htake : (n' ++ [y]).take (n'.length + 1) = n' ++ [y] := 𝔰 (by simp)
              rw [htake, 𝓯, 𝔙, hn'sum]
              have hlt := hsum_pos p' (fun x hx => hPpos x (hp'fs ▸ 𝒬.mpr hx)) a ha_lt
              rw [hp'sum] at hlt
              omega
          · have hb_le : b ≤ n'.length := by omega
            rw [𝓷 hb_le]
            by_cases htop' : a = p'.length ∧ b = n'.length
            · rw [htop'.1, htop'.2, 𝓼, 𝓼, hp'sum, hn'sum]
              omega
            · have hne' : a ≠ p'.length ∨ b ≠ n'.length := by tauto
              exact hvalid' a b ha hb_le h0 hne'

lemma kth_smallest_diff_strict_anti {S : Finset ℤ} (hpos : ∀ x ∈ S, 0 < x)
    {a : ℤ} (ha : a ∈ S) (q : ℕ) (hq : q < (S.erase a).card) :
    let l1 := S.sort (· ≥ ·)
    let l2 := (S.erase a).sort (· ≥ ·)
    (∑ x ∈ S.erase a, x) - l2[q]'(by rw [𝓹]; exact hq) <
    (∑ x ∈ S, x) - l1[q]'(by rw [𝓹]; have := 𝒿 ha; omega) := by
  intro l1 l2
  have hsum : (∑ x ∈ S.erase a, x) = (∑ x ∈ S, x) - a := by
    have := 𝓓 S (fun x => x) ha; omega
  rw [hsum]
  have ha_pos : 0 < a := hpos a ha
  have h1_len : l1.length = S.card := 𝓹 _
  have h2_len : l2.length = (S.erase a).card := 𝓹 _
  have hq1 : q < l1.length := by rw [h1_len]; have := 𝒿 ha; omega
  have hq2 : q < l2.length := by rw [h2_len]; exact hq
  have hl2_mem : l2[q]'hq2 ∈ S.erase a := (𝔥 (· ≥ ·)).mp (𝒽 hq2)
  have hl2_pos : 0 < l2[q]'hq2 := hpos _ (𝓻 hl2_mem)
  by_cases hale : l1[q]'hq1 ≤ a
  · omega
  · push Not at hale
    have hle : l1[q]'hq1 ≤ l2[q]'hq2 := by
      by_contra hlt; push Not at hlt
      let big1 := (l1.take (q + 1)).toFinset
      let big2 := (l2.take q).toFinset
      have hl1_nd : l1.Nodup := 𝕉 S (· ≥ ·)
      have hl2_nd : l2.Nodup := 𝕉 (S.erase a) (· ≥ ·)
      have hcard1 : big1.card = q + 1 := by
        rw [𝒲 hl1_nd.take, 𝔊, min_eq_left (by omega)]
      have hcard2 : big2.card ≤ q := by
        calc big2.card ≤ (l2.take q).length := Ŀ _
          _ = q := by rw [𝔊, min_eq_left (by omega)]
      have hsub : big1 ⊆ big2 := by
        intro z hz
        rw [𝒬] at hz
        obtain ⟨j, hj, rfl⟩ := 𝔖.mp hz
        rw [𝔊, min_eq_left (by omega)] at hj
        have hget : (l1.take (q + 1))[j]'(by rw [𝔊, min_eq_left (by omega)]; exact hj) =
            l1[j]'(by omega) := 𝔕
        rw [hget]
        have hge_lq : l1[j]'(by omega) ≥ l1[q]'hq1 := by
          have hpw := 𝔶 S (· ≥ ·)
          by_cases hjeq : j = q
          · subst hjeq; exact le_refl _
          · exact 𝔒.mp hpw j q (by rw [𝓹]; have := 𝒿 ha; omega) hq1 (by omega)
        have hmemS : l1[j]'(by omega) ∈ S := (𝔥 (· ≥ ·)).mp (𝒽 _)
        have hne_a : l1[j]'(by omega) ≠ a := by omega
        have hmem_l2 : l1[j]'(by omega) ∈ l2 := (𝔥 (· ≥ ·)).mpr (𝒾.mpr ⟨hne_a, hmemS⟩)
        obtain ⟨r, hr, hreq⟩ := 𝔖.mp hmem_l2
        have hr_lt : r < q := by
          by_contra hrge; push Not at hrge
          have hpw2 := 𝔶 (S.erase a) (· ≥ ·)
          have hle2 : l2[q]'hq2 ≥ l2[r]'hr := by
            by_cases heq : q = r
            · subst heq; exact le_refl _
            · exact 𝔒.mp hpw2 q r hq2 hr (by omega)
          omega
        rw [𝒬, ← hreq]
        have : l2[r]'hr = (l2.take q)[r]'(by rw [𝔊, min_eq_left (by omega)]; exact hr_lt) :=
          𝔕.symm
        rw [this]
        exact 𝒽 _
      have := 𝒤 hsub
      omega
    omega

lemma avoid_bound_pos {K r : ℕ} (Y : Fin K → Finset ℤ)
    (S S' : ℕ → Finset ℤ) (a : ℕ → ℤ)
    (hpos : ∀ x ∈ S 0, 0 < x)
    (hS_step : ∀ t < r, a t ∈ S' t ∧ S' t ⊆ S t ∧ S (t + 1) = (S t).erase (a t) ∧
      (S t).card ≤ (S' t).card + 2)
    (hS_end : S r = ∅)
    (hgreedy : ∀ t < r,
      let σ := ∑ x ∈ S t, x
      (∀ j : Fin K, σ - a t ∉ Y j) ∨
      ∃ i : Fin K,
        (∀ x ∈ S' t, ∃ j : Fin K, σ - x ∈ Y j) ∧
        (∀ j : Fin K, j < i → ∀ x ∈ S' t, σ - x ∉ Y j) ∧
        (∃ x ∈ S' t, σ - x ∈ Y i) ∧
        (((∀ x ∈ S' t, σ - x ∈ Y i) ∧ ∀ x ∈ S' t, x ≤ a t) ∨
         ((σ - a t ∉ Y i) ∧ ∀ x ∈ S' t, σ - x ∉ Y i → x ≤ a t))) :
    ∀ (j : Fin K) (L : ℕ), 0 < L →
      ((𝒱 (r + 1)).filter fun t => (∑ x ∈ S t, x) ∈ Y j).card ≤
        (Y j).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < j), (Y i).card := by
  classical
  have hS_sub : ∀ t ≤ r, S t ⊆ S 0 := by
    intro t ht
    induction t with
    | zero => exact Subset.rfl
    | succ t ih =>
      have hst := hS_step t (by omega)
      rw [hst.2.2.1]
      exact Subset.trans (𝔗 _ _) (ih (by omega))
  have hS_pos : ∀ t ≤ r, ∀ x ∈ S t, 0 < x := fun t ht x hx => hpos x (hS_sub t ht hx)
  have hS_card : ∀ t ≤ r, (S t).card = r - t := by
    intro t ht
    have hdown : ∀ d ≤ r, (S (r - d)).card = d := by
      intro d hd
      induction d with
      | zero => simp [hS_end]
      | succ d ih =>
        have hlt : r - (d + 1) < r := by omega
        have hst := hS_step (r - (d + 1)) hlt
        have heq : r - (d + 1) + 1 = r - d := by omega
        have hmem : a (r - (d + 1)) ∈ S (r - (d + 1)) := hst.2.1 hst.1
        have her := hst.2.2.1
        rw [heq] at her
        have hcd := 𝓲 hmem
        rw [← her, ih (by omega)] at hcd
        omega
    simpa [Nat.sub_sub_self ht] using hdown (r - t) (𝕷 r t)
  let σ : ℕ → ℤ := fun t => ∑ x ∈ S t, x
  have hσ_step : ∀ t < r, σ (t + 1) = σ t - a t := by
    intro t ht
    have hst := hS_step t ht
    have hmem : a t ∈ S t := hst.2.1 hst.1
    dsimp only [σ]
    rw [hst.2.2.1]
    have := 𝓓 (S t) (fun x => x) hmem
    omega
  have hσ_anti : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ r → σ t₂ < σ t₁ := by
    intro t₁ t₂ hlt hle
    induction hlt with
    | refl =>
      have hst := hS_step t₁ (by omega)
      have ha_pos : 0 < a t₁ := hS_pos t₁ (by omega) _ (hst.2.1 hst.1)
      rw [hσ_step t₁ (by omega)]; omega
    | @step m hlt ih =>
      have hst := hS_step m (by omega)
      have ha_pos : 0 < a m := hS_pos m (by omega) _ (hst.2.1 hst.1)
      have h1 := ih (by omega)
      rw [hσ_step m (by omega)]; omega
  have hσ_le : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ r → σ t₂ ≤ σ t₁ := by
    intro t₁ t₂ hle hr
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hσ_anti t₁ t₂ hlt hr)
  let isIStep (i : Fin K) (t : ℕ) : Prop :=
    t < r ∧
    (∀ x ∈ S' t, ∃ j : Fin K, σ t - x ∈ Y j) ∧
    (∀ j : Fin K, j < i → ∀ x ∈ S' t, σ t - x ∉ Y j) ∧
    (∃ x ∈ S' t, σ t - x ∈ Y i) ∧
    (((∀ x ∈ S' t, σ t - x ∈ Y i) ∧ ∀ x ∈ S' t, x ≤ a t) ∨
     ((σ t - a t ∉ Y i) ∧ ∀ x ∈ S' t, σ t - x ∉ Y i → x ≤ a t))
  have hiStep_bound : ∀ i : Fin K, ((𝒱 r).filter (isIStep i)).card ≤ 4 * (Y i).card := by
    intro i
    let T := (𝒱 r).filter (isIStep i)
    have hne_inter : ∀ t ∈ T, (((S' t).image fun x => σ t - x) ∩ Y i).Nonempty := by
      intro t ht
      have his := (𝒜.mp ht).2
      obtain ⟨x, hx, hxy⟩ := his.2.2.2.1
      exact ⟨σ t - x, 𝔁.mpr ⟨𝒰 _ hx, hxy⟩⟩
    let y : ℕ → ℤ := fun t =>
      if h : (((S' t).image fun x => σ t - x) ∩ Y i).Nonempty
      then ((((S' t).image fun x => σ t - x) ∩ Y i)).min' h
      else 0
    have hy_mem : ∀ t ∈ T, y t ∈ (((S' t).image fun x => σ t - x) ∩ Y i) := fun t ht => by
      simp only [y, dif_pos (hne_inter t ht)]; exact 𝕪 _ _
    have hy_min : ∀ t ∈ T, ∀ z ∈ (((S' t).image fun x => σ t - x) ∩ Y i), y t ≤ z := fun t ht z hz => by
      simp only [y, dif_pos (hne_inter t ht)]; exact 𝕴 _ _ hz
    let T_A := T.filter fun t => ∃ x ∈ S' t, σ t - x < y t
    let T_B := T.filter fun t => ∀ x ∈ S' t, y t ≤ σ t - x
    have hT_split : T.card ≤ T_A.card + T_B.card := by
      calc T.card ≤ (T_A ∪ T_B).card := 𝒤 fun t ht => by
            rw [𝒸]; by_cases h : ∃ x ∈ S' t, σ t - x < y t
            · exact Or.inl (𝒜.mpr ⟨ht, h⟩)
            · push Not at h; exact Or.inr (𝒜.mpr ⟨ht, h⟩)
        _ ≤ T_A.card + T_B.card := 𝓈 _ _
    have hTA_le : T_A.card ≤ (Y i).card := by
      refine 𝒯 y (fun t ht => (𝔁.mp (hy_mem t (𝒜.mp ht).1)).2) ?_
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      suffices hmono : ∀ u ∈ T_A, ∀ v ∈ T_A, u < v → y v < y u by
        rcases lt_or_gt_of_ne hne with h | h
        · linarith [hmono t₁ ht₁ t₂ ht₂ h]
        · linarith [hmono t₂ ht₂ t₁ ht₁ h]
      intro u hu v hv huv
      have huT := (𝒜.mp hu).1
      have hvT := (𝒜.mp hv).1
      have his_u := (𝒜.mp huT).2
      have his_v := (𝒜.mp hvT).2
      obtain ⟨x₀, hx₀, hx₀lt⟩ := (𝒜.mp hu).2
      have hx₀_notY : σ u - x₀ ∉ Y i := fun hm =>
        not_lt_of_ge (hy_min u huT _ (𝔁.mpr ⟨𝒰 _ hx₀, hm⟩)) hx₀lt
      have hxa_le : x₀ ≤ a u := by
        rcases his_u.2.2.2.2 with ⟨hall, _⟩ | ⟨_, hmax⟩
        · exact (hx₀_notY (hall x₀ hx₀)).elim
        · exact hmax x₀ hx₀ hx₀_notY
      have hσu1 : σ (u + 1) < y u := by rw [hσ_step u his_u.1]; omega
      have hσv_le : σ v ≤ σ (u + 1) := hσ_le (u + 1) v (by omega) (by omega)
      obtain ⟨xv, hxv_mem, hxv_eq⟩ := 𝒠.mp (𝔁.mp (hy_mem v hvT)).1
      have hxv_pos : 0 < xv := hS_pos v (by omega) xv ((hS_step v his_v.1).2.1 hxv_mem)
      omega
    let T_B_q (q : ℕ) := T_B.filter fun t =>
      ∃ hq : q < ((S t).sort (· ≥ ·)).length, y t = σ t - ((S t).sort (· ≥ ·))[q]'hq
    have hTB_cov : T_B ⊆ T_B_q 0 ∪ T_B_q 1 ∪ T_B_q 2 := by
      intro t ht
      have htT := (𝒜.mp ht).1
      have hmin_all := (𝒜.mp ht).2
      have his := (𝒜.mp htT).2
      have hst := hS_step t his.1
      obtain ⟨x, hxS', hxeq⟩ := 𝒠.mp (𝔁.mp (hy_mem t htT)).1
      have hxS : x ∈ S t := hst.2.1 hxS'
      let l := (S t).sort (· ≥ ·)
      have hxl : x ∈ l := (𝔥 (· ≥ ·)).mpr hxS
      obtain ⟨q, hq, hqeq⟩ := 𝔖.mp hxl
      have hq_le2 : q ≤ 2 := by
        let big := (l.take q).toFinset
        have hl_nd : l.Nodup := 𝕉 (S t) (· ≥ ·)
        have hbig_card : big.card = q := by
          rw [𝒲 hl_nd.take, 𝔊, min_eq_left (by omega)]
        have hbig_sub : big ⊆ S t \ S' t := by
          intro z hz
          rw [𝒬] at hz
          obtain ⟨j, hj, rfl⟩ := 𝔖.mp hz
          rw [𝔊, min_eq_left (by omega)] at hj
          have hget : (l.take q)[j]'(by rw [𝔊, min_eq_left (by omega)]; exact hj) =
              l[j]'(by omega) := 𝔕
          rw [hget]
          have hmemS : l[j]'(by omega) ∈ S t := (𝔥 (· ≥ ·)).mp (𝒽 _)
          have hgt : l[j]'(by omega) > x := by
            have hpw := 𝔶 (S t) (· ≥ ·)
            have hge : l[j]'(by omega) ≥ l[q]'hq :=
              𝔒.mp hpw j q (by dsimp only [l] at hq; omega) hq (by omega)
            have hne : l[j]'(by omega) ≠ l[q]'hq := by
              intro e; exact (by omega : j ≠ q) ((𝓽 hl_nd).mp e)
            rw [hqeq] at hge hne; omega
          rw [𝓂]
          refine ⟨hmemS, fun hzS' => ?_⟩
          have := hmin_all _ hzS'
          omega
        have hdiff_card : (S t \ S' t).card ≤ 2 := by
          have := 𝓬 (s := S' t) (t := S t)
          rw [𝓥.mpr hst.2.1] at this
          omega
        have := 𝒤 hbig_sub
        omega
      have hq_mem : t ∈ T_B_q q := 𝒜.mpr ⟨ht, ⟨hq, by rw [hqeq, hxeq]⟩⟩
      have h012 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases h012 with rfl | rfl | rfl
      · exact 𝒩 _ (𝒩 _ hq_mem)
      · exact 𝒩 _ (𝒶 _ hq_mem)
      · exact 𝒶 _ hq_mem
    have hTBq_le : ∀ q : ℕ, (T_B_q q).card ≤ (Y i).card := by
      intro q
      refine 𝒯 y (fun t ht =>
        (𝔁.mp (hy_mem t (𝒜.mp (𝒜.mp ht).1).1)).2) ?_
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      suffices hmono : ∀ u ∈ T_B_q q, ∀ v ∈ T_B_q q, u < v → y v < y u by
        rcases lt_or_gt_of_ne hne with h | h
        · linarith [hmono t₁ ht₁ t₂ ht₂ h]
        · linarith [hmono t₂ ht₂ t₁ ht₁ h]
      intro u hu v hv huv
      obtain ⟨huq, hyu⟩ := (𝒜.mp hu).2
      obtain ⟨hvq, hyv⟩ := (𝒜.mp hv).2
      have hu_lt : u < r := (𝒜.mp (𝒜.mp (𝒜.mp hu).1).1).2.1
      have hv_lt : v < r := (𝒜.mp (𝒜.mp (𝒜.mp hv).1).1).2.1
      rw [hyu, hyv]
      have hstep_dec : ∀ w, u ≤ w → w < v →
          ∃ hw1 : q < ((S (w + 1)).sort (· ≥ ·)).length,
          ∃ hw0 : q < ((S w).sort (· ≥ ·)).length,
            σ (w + 1) - ((S (w + 1)).sort (· ≥ ·))[q]'hw1 <
            σ w - ((S w).sort (· ≥ ·))[q]'hw0 := by
        intro w hwu hwv
        have hq_v : q < (S v).card := by rw [𝓹] at hvq; exact hvq
        have hw1_c : q < (S (w + 1)).card := by
          rw [hS_card (w + 1) (by omega)]; rw [hS_card v (by omega)] at hq_v; omega
        have hw0_c : q < (S w).card := by
          rw [hS_card w (by omega)]; rw [hS_card v (by omega)] at hq_v; omega
        have hst := hS_step w (by omega)
        have hlt := kth_smallest_diff_strict_anti (hS_pos w (by omega)) (hst.2.1 hst.1) q
          (by rw [← hst.2.2.1]; exact hw1_c)
        refine ⟨by rw [𝓹]; exact hw1_c, by rw [𝓹]; exact hw0_c, ?_⟩
        simpa only [σ, hst.2.2.1] using hlt
      have hind : ∀ d, u + d ≤ v →
          ∀ hd : q < ((S (u + d)).sort (· ≥ ·)).length,
            d > 0 → σ (u + d) - ((S (u + d)).sort (· ≥ ·))[q]'hd <
              σ u - ((S u).sort (· ≥ ·))[q]'huq := by
        intro d
        induction d with
        | zero => intro _ _ h0; omega
        | succ d ihd =>
          intro hle hd _
          obtain ⟨hw1, hw0, hlt⟩ := hstep_dec (u + d) (by omega) (by omega)
          by_cases hd0 : d = 0
          · subst hd0; simpa using hlt
          · have hprev := ihd (by omega) hw0 (by omega)
            have hsame : ((S (u + (d + 1))).sort (· ≥ ·))[q]'hd =
                ((S (u + d + 1)).sort (· ≥ ·))[q]'hw1 := by congr 1
            have hσ_eq : σ (u + (d + 1)) = σ (u + d + 1) := by rw [← Nat.add_assoc]
            omega
      have hv_eq : u + (v - u) = v := by omega
      have hres := hind (v - u) (by omega) (by simpa [hv_eq] using hvq) (by omega)
      simpa [hv_eq] using hres
    have hTB_le : T_B.card ≤ 3 * (Y i).card := by
      calc T_B.card ≤ (T_B_q 0 ∪ T_B_q 1 ∪ T_B_q 2).card := 𝒤 hTB_cov
        _ ≤ (T_B_q 0 ∪ T_B_q 1).card + (T_B_q 2).card := 𝓈 _ _
        _ ≤ (T_B_q 0).card + (T_B_q 1).card + (T_B_q 2).card := by linarith [𝓈 (T_B_q 0) (T_B_q 1)]
        _ ≤ 3 * (Y i).card := by linarith [hTBq_le 0, hTBq_le 1, hTBq_le 2]
    change T.card ≤ 4 * (Y i).card
    omega
  intro j L hL
  let Hit := (𝒱 (r + 1)).filter fun t => σ t ∈ Y j
  let HitShift := (𝒱 r).filter fun s => σ (s + 1) ∈ Y j
  have hHit_le : Hit.card ≤ HitShift.card + 1 := by
    have hsub : Hit ⊆ insert 0 (HitShift.image (· + 1)) := by
      intro t ht
      rw [𝒜, 𝒣] at ht
      cases t with
      | zero => exact 𝔫 0 _
      | succ s =>
        apply 𝓎
        exact 𝒠.mpr ⟨s, 𝒜.mpr ⟨𝒣.mpr (by omega), ht.2⟩, rfl⟩
    calc Hit.card ≤ (insert 0 (HitShift.image (· + 1))).card := 𝒤 hsub
      _ ≤ (HitShift.image (· + 1)).card + 1 := 𝔳 _ _
      _ ≤ HitShift.card + 1 := by linarith [𝒷 (f := (· + 1)) (s := HitShift)]
  let Small := (𝒱 r).filter fun s => r - s ≤ L + 2
  let FullJ := HitShift.filter fun s => L + 3 ≤ r - s ∧ isIStep j s
  let EarlyI := (𝒝.filter (· < j)).biUnion fun i => (𝒱 r).filter (isIStep i)
  have hHS_sub : HitShift ⊆ Small ∪ FullJ ∪ EarlyI := by
    intro s hs
    have hs_lt : s < r := 𝒣.mp (𝒜.mp hs).1
    have hσs1 : σ (s + 1) ∈ Y j := (𝒜.mp hs).2
    have hσs1' : σ s - a s ∈ Y j := by rw [← hσ_step s hs_lt]; exact hσs1
    rcases hgreedy s hs_lt with hskip | ⟨i, h1, h2, h3, h4⟩
    · exact (hskip j hσs1').elim
    · have his_i : isIStep i s := ⟨hs_lt, h1, h2, h3, h4⟩
      have hile : i ≤ j := by
        by_contra hgt; push Not at hgt
        exact h2 j hgt (a s) (hS_step s hs_lt).1 hσs1'
      rcases eq_or_lt_of_le hile with rfl | hilt
      · by_cases hsm : r - s ≤ L + 2
        · exact 𝒩 _ (𝒩 _ (𝒜.mpr ⟨𝒣.mpr hs_lt, hsm⟩))
        · exact 𝒩 _ (𝒶 _ (𝒜.mpr ⟨hs, by omega, his_i⟩))
      · exact 𝒶 _ (𝓇.mpr ⟨i, 𝒜.mpr ⟨𝒞 _, hilt⟩,
          𝒜.mpr ⟨𝒣.mpr hs_lt, his_i⟩⟩)
  have hSmall_le : Small.card ≤ L + 2 := by
    have hsub : Small ⊆ (𝒱 (L + 2)).image (fun d => r - 1 - d) := by
      intro s hs
      rw [𝒜, 𝒣] at hs
      exact 𝒠.mpr ⟨r - 1 - s, 𝒣.mpr (by omega), by omega⟩
    calc Small.card ≤ ((𝒱 (L + 2)).image (fun d => r - 1 - d)).card := 𝒤 hsub
      _ ≤ (𝒱 (L + 2)).card := 𝒷
      _ = L + 2 := 𝓠 _
  have hFullJ_le : FullJ.card ≤ (Y j).card / L := by
    let Blk : ℕ → Finset ℤ := fun s => ((S' s).erase (a s)).image fun x => σ s - x
    have hBlk_sub : ∀ s ∈ FullJ, Blk s ⊆ Y j := by
      intro s hs
      have hhs := (𝒜.mp hs).1
      have hlt : s < r := 𝒣.mp (𝒜.mp hhs).1
      have hσs1 : σ s - a s ∈ Y j := by rw [← hσ_step s hlt]; exact (𝒜.mp hhs).2
      have his := (𝒜.mp hs).2.2
      have hall : ∀ x ∈ S' s, σ s - x ∈ Y j := by
        rcases his.2.2.2.2 with ⟨hall, _⟩ | ⟨hnot, _⟩
        · exact hall
        · exact (hnot hσs1).elim
      intro z hz
      rcases 𝒠.mp hz with ⟨x, hx, rfl⟩
      exact hall x (𝓻 hx)
    have hBlk_range : ∀ s ∈ FullJ, ∀ z ∈ Blk s, σ (s + 1) < z ∧ z < σ s := by
      intro s hs z hz
      have hhs := (𝒜.mp hs).1
      have hlt : s < r := 𝒣.mp (𝒜.mp hhs).1
      have hσs1 : σ s - a s ∈ Y j := by rw [← hσ_step s hlt]; exact (𝒜.mp hhs).2
      have his := (𝒜.mp hs).2.2
      have hmax : ∀ x ∈ S' s, x ≤ a s := by
        rcases his.2.2.2.2 with ⟨_, hmax⟩ | ⟨hnot, _⟩
        · exact hmax
        · exact (hnot hσs1).elim
      rcases 𝒠.mp hz with ⟨x, hx, rfl⟩
      rw [𝒾] at hx
      have hx_pos : 0 < x := hS_pos s (by omega) x ((hS_step s hlt).2.1 hx.2)
      have hx_lt : x < a s := lt_of_le_of_ne (hmax x hx.2) hx.1
      rw [hσ_step s hlt]
      omega
    have hBlk_disj : 𝔾 (FullJ : Set ℕ) Blk := by
      intro s₁ hs₁ s₂ hs₂ hne
      dsimp only [𝖛]
      rw [𝒢]
      intro z hz1 hz2
      have hr1 := hBlk_range s₁ hs₁ z hz1
      have hr2 := hBlk_range s₂ hs₂ z hz2
      have hlt1 : s₁ < r := (𝒜.mp hs₁).2.2.1
      have hlt2 : s₂ < r := (𝒜.mp hs₂).2.2.1
      rcases lt_or_gt_of_ne hne with h | h
      · have := hσ_le (s₁ + 1) s₂ (by omega) (by omega); omega
      · have := hσ_le (s₂ + 1) s₁ (by omega) (by omega); omega
    have hBlk_card : ∀ s ∈ FullJ, L ≤ (Blk s).card := by
      intro s hs
      have hbig : L + 3 ≤ r - s := (𝒜.mp hs).2.1
      have hlt : s < r := (𝒜.mp hs).2.2.1
      have hst := hS_step s hlt
      have hinj : 𝔪 (fun x : ℤ => σ s - x) ((S' s).erase (a s)) := fun x _ y _ e => by
        dsimp only at e; omega
      rw [𝓁 hinj, 𝒿 hst.1]
      have hSc := hS_card s (by omega)
      omega
    have htot : FullJ.card * L ≤ (Y j).card := by
      calc FullJ.card * L = ∑ _s ∈ FullJ, L := by rw [𝓅, smul_eq_mul]
        _ ≤ ∑ s ∈ FullJ, (Blk s).card := 𝒺 hBlk_card
        _ = (FullJ.biUnion Blk).card := (𝕃 hBlk_disj).symm
        _ ≤ (Y j).card := 𝒤 (𝖇.mpr hBlk_sub)
    exact (Nat.le_div_iff_mul_le hL).mpr htot
  have hEarly_le : EarlyI.card ≤ 4 * ∑ i ∈ 𝒝.filter (· < j), (Y i).card := by
    calc EarlyI.card ≤ ∑ i ∈ 𝒝.filter (· < j), ((𝒱 r).filter (isIStep i)).card := 𝓦
      _ ≤ ∑ i ∈ 𝒝.filter (· < j), 4 * (Y i).card := 𝒺 fun i _ => hiStep_bound i
      _ = 4 * ∑ i ∈ 𝒝.filter (· < j), (Y i).card := by rw [𝔘]
  have hHS_le : HitShift.card ≤ Small.card + FullJ.card + EarlyI.card := by
    calc HitShift.card ≤ (Small ∪ FullJ ∪ EarlyI).card := 𝒤 hHS_sub
      _ ≤ (Small ∪ FullJ).card + EarlyI.card := 𝓈 _ _
      _ ≤ Small.card + FullJ.card + EarlyI.card := by linarith [𝓈 Small FullJ]
  change Hit.card ≤ (Y j).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < j), (Y i).card
  omega

def IsGreedyStep {K : ℕ} (Y : Fin K → Finset ℤ) (σ : ℤ) (S' : Finset ℤ) (a : ℤ) : Prop :=
  (∀ j : Fin K, σ - a ∉ Y j) ∨
  ∃ i : Fin K,
    (∀ x ∈ S', ∃ j : Fin K, σ - x ∈ Y j) ∧
    (∀ j : Fin K, j < i → ∀ x ∈ S', σ - x ∉ Y j) ∧
    (∃ x ∈ S', σ - x ∈ Y i) ∧
    (((∀ x ∈ S', σ - x ∈ Y i) ∧ ∀ x ∈ S', x ≤ a) ∨
     ((σ - a ∉ Y i) ∧ ∀ x ∈ S', σ - x ∉ Y i → x ≤ a))

lemma exists_greedy_pick_pos {K : ℕ} (Y : Fin K → Finset ℤ) (σ : ℤ) (S' : Finset ℤ)
    (hS' : S'.Nonempty) :
    ∃ a ∈ S', IsGreedyStep Y σ S' a := by
  classical
  by_cases hskip : ∃ a ∈ S', ∀ j : Fin K, σ - a ∉ Y j
  · obtain ⟨a, ha, hna⟩ := hskip
    exact ⟨a, ha, Or.inl hna⟩
  · push Not at hskip
    let I : Finset (Fin K) := 𝒝.filter fun j : Fin K => ∃ x ∈ S', σ - x ∈ Y j
    have hIne : I.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hS'
      obtain ⟨j₀, hj₀⟩ := hskip x₀ hx₀
      exact ⟨j₀, 𝒜.mpr ⟨𝒞 _, x₀, hx₀, hj₀⟩⟩
    let i : Fin K := I.min' hIne
    have hi_mem : i ∈ I := 𝕪 I hIne
    have hi_ex : ∃ x ∈ S', σ - x ∈ Y i := (𝒜.mp hi_mem).2
    have hi_min : ∀ j : Fin K, j < i → ∀ x ∈ S', σ - x ∉ Y j := by
      intro j hj x hx hxy
      have hjI : j ∈ I := 𝒜.mpr ⟨𝒞 _, x, hx, hxy⟩
      exact not_lt_of_ge (𝕴 I j hjI) hj
    by_cases hall : ∀ x ∈ S', σ - x ∈ Y i
    · refine ⟨S'.max' hS', 𝕑 S' hS', Or.inr ⟨i, hskip, hi_min, hi_ex, Or.inl ⟨hall, ?_⟩⟩⟩
      intro x hx; exact 𝕖 S' x hx
    · push Not at hall
      let U : Finset ℤ := S'.filter fun x => σ - x ∉ Y i
      have hUne : U.Nonempty := by
        obtain ⟨x, hx, hnx⟩ := hall
        exact ⟨x, 𝒜.mpr ⟨hx, hnx⟩⟩
      let a := U.max' hUne
      have haU : a ∈ U := 𝕑 U hUne
      have haS' : a ∈ S' := (𝒜.mp haU).1
      have ha_notY : σ - a ∉ Y i := (𝒜.mp haU).2
      refine ⟨a, haS', Or.inr ⟨i, hskip, hi_min, hi_ex, Or.inr ⟨ha_notY, ?_⟩⟩⟩
      intro x hx hnx
      exact 𝕖 U x (𝒜.mpr ⟨hx, hnx⟩)

def ValidTrace {K : ℕ} (Y : Fin K → Finset ℤ) (S₀ : Finset ℤ)
    (l : List ℤ) (sgn : ℤ) (S S' : ℕ → Finset ℤ) (a : ℕ → ℤ) : Prop :=
  S 0 = S₀ ∧ S S₀.card = ∅ ∧
  (∀ t ≤ S₀.card, sgn * (l.take (S₀.card - t)).sum = ∑ x ∈ S t, x) ∧
  (∀ t < S₀.card, a t ∈ S' t ∧ S' t ⊆ S t ∧ S (t + 1) = (S t).erase (a t) ∧
    (S t).card ≤ (S' t).card + 2) ∧
  (∀ t < S₀.card, IsGreedyStep Y (∑ x ∈ S t, x) (S' t) (a t))

lemma greedy_pos_delta_aux {K : ℕ} (Yp Ym : Fin K → Finset ℤ) (δ : ℤ) (hδ_pos : 0 < δ) :
    ∀ (sz : ℕ) (P N : Finset ℤ), P.card + N.card = sz →
      (∀ x ∈ P, 0 < x) → (∀ y ∈ N, y < 0) →
      (∀ y ∈ N, δ ≠ -y) → (P.Nonempty → δ ≠ -(∑ y ∈ N, y)) →
      ∃ (p n : List ℤ)
        (SP SP' : ℕ → Finset ℤ) (aP : ℕ → ℤ)
        (SN SN' : ℕ → Finset ℤ) (aN : ℕ → ℤ),
        p.Nodup ∧ p.toFinset = P ∧ n.Nodup ∧ n.toFinset = N ∧
        (∀ a b : ℕ, a ≤ p.length → b ≤ n.length →
          (a ≠ p.length ∨ b ≠ n.length) →
          (p.take a).sum + δ + (n.take b).sum ≠ 0) ∧
        ValidTrace Yp P p 1 SP SP' aP ∧
        ValidTrace (fun j => (Ym j).image (-·)) (N.image (-·)) n (-1) SN SN' aN := by
  intro sz
  induction sz with
  | zero =>
    intro P N hsz _ _ _ _
    have hPe : P = ∅ := 𝓳.mp (by omega)
    have hNe : N = ∅ := 𝓳.mp (by omega)
    subst hPe; subst hNe
    refine ⟨[], [], fun _ => ∅, fun _ => ∅, fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ => 0, 𝔭, rfl, 𝔭, rfl, ?_, ?_, ?_⟩
    · intro a b ha hb hne; simp at ha hb hne; omega
    · refine ⟨rfl, rfl, fun t ht => by simp at ht ⊢, fun t ht => by simp at ht, fun t ht => by simp at ht⟩
    · refine ⟨by simp, by simp, fun t ht => by simp at ht ⊢, fun t ht => by simp at ht, fun t ht => by simp at ht⟩
  | succ k ih =>
    intro P N hsz hPpos hNneg hδ_notN hδ_notSumN
    have hsum_pos : ∀ (l : List ℤ), (∀ x ∈ l, 0 < x) → ∀ a < l.length, (l.take a).sum < l.sum := by
      intro l hl a ha
      have hsp : l = l.take a ++ l.drop a := (𝔎 a l).symm
      have hsum_eq : l.sum = (l.take a).sum + (l.drop a).sum := by
        conv_lhs => rw [hsp]; exact 𝓯
      have hne : l.drop a ≠ [] := by simp; omega
      have hdrop_pos : 0 < (l.drop a).sum := by
        cases hd : l.drop a with
        | nil => exact (hne hd).elim
        | cons z zs =>
          simp only [𝔜]
          have hz : 0 < z := hl z (by rw [hsp]; simp [hd])
          have hzs : 0 ≤ zs.sum := 𝕓 fun w hw => le_of_lt (hl w (by rw [hsp]; simp [hd, hw]))
          omega
      omega
    have hneg_sum_le : ∀ (m : List ℤ), (∀ w ∈ m, w < 0) → m.sum ≤ 0 := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons u us ih_m =>
        intro hm; simp only [𝔜]
        have hu : u < 0 := hm u (by simp)
        have hus : us.sum ≤ 0 := ih_m fun w hw => hm w (by simp [hw])
        omega
    have hsum_neg : ∀ (l : List ℤ), (∀ x ∈ l, x < 0) → ∀ b < l.length, l.sum < (l.take b).sum := by
      intro l hl b hb
      have hsp : l = l.take b ++ l.drop b := (𝔎 b l).symm
      have hsum_eq : l.sum = (l.take b).sum + (l.drop b).sum := by
        conv_lhs => rw [hsp]; exact 𝓯
      have hne : l.drop b ≠ [] := by simp; omega
      have hdrop_neg : (l.drop b).sum < 0 := by
        cases hd : l.drop b with
        | nil => exact (hne hd).elim
        | cons z zs =>
          simp only [𝔜]
          have hz : z < 0 := hl z (by rw [hsp]; simp [hd])
          have hzs : zs.sum ≤ 0 := hneg_sum_le zs fun w hw => hl w (by rw [hsp]; simp [hd, hw])
          omega
      omega
    let π := ∑ x ∈ P, x
    let ν := ∑ y ∈ N, y
    by_cases hbranch : 0 ≤ π + δ + ν ∧ P.Nonempty
    · rcases hbranch with ⟨hge, hPne⟩
      let P' := P.erase (π + δ + ν)
      have hP'ne : P'.Nonempty := by
        by_cases hP1 : P.card = 1
        · obtain ⟨x, rfl⟩ := 𝔋.mp hP1
          have hne : x ≠ π + δ + ν := by
            have hπx : π = x := by simp [π]
            have hnot := hδ_notSumN (ĝ x)
            dsimp only [ν] at *; omega
          exact ⟨x, 𝒾.mpr ⟨hne, 𝓿 x⟩⟩
        · have hP2 : 2 ≤ P.card := by have := hPne.card_pos; omega
          rw [← 𝓗]
          dsimp only [P']
          by_cases hm : π + δ + ν ∈ P
          · rw [𝒿 hm]; omega
          · rw [𝓍 hm]; omega
      obtain ⟨x, hxP', hgreedy_x⟩ := exists_greedy_pick_pos Yp π P' hP'ne
      have hx_ne : x ≠ π + δ + ν := (𝒾.mp hxP').1
      have hxP : x ∈ P := (𝒾.mp hxP').2
      have hPcard_pos : 0 < P.card := hPne.card_pos
      have hcard_er : (P.erase x).card + N.card = k := by
        rw [𝒿 hxP]; omega
      obtain ⟨p', n', SP', SP'', aP', SN, SN', aN,
        hp'nd, hp'fs, hn'nd, hn'fs, hvalid', htrP', htrN⟩ :=
        ih (P.erase x) N hcard_er
          (fun z hz => hPpos z (𝓻 hz)) hNneg hδ_notN
          (fun _ => hδ_notSumN hPne)
      rcases htrP' with ⟨hSP'0, hSP'end, hSP'sum, hSP'step, hSP'gr⟩
      have hx_not_p' : x ∉ p' := by
        intro hm; have : x ∈ p'.toFinset := 𝒬.mpr hm
        rw [hp'fs] at this; exact (𝕀 x P) this
      have hp'len : p'.length = (P.erase x).card := by
        rw [← hp'fs, 𝒲 hp'nd]
      have hp'sum : p'.sum = π - x := by
        have h1 : p'.sum = ∑ z ∈ P.erase x, z := by rw [← hp'fs, 𝓶 _ hp'nd]; simp
        have h2 := 𝓓 P (fun z => z) hxP
        dsimp only [π]; linarith
      have hn'sum : n'.sum = ν := by
        dsimp only [ν]; rw [← hn'fs, 𝓶 _ hn'nd]; simp
      let SP : ℕ → Finset ℤ := fun t => match t with | 0 => P | t + 1 => SP' t
      let SP_allow : ℕ → Finset ℤ := fun t => match t with | 0 => P' | t + 1 => SP'' t
      let aP : ℕ → ℤ := fun t => match t with | 0 => x | t + 1 => aP' t
      have hPcard_succ : P.card = (P.erase x).card + 1 := (𝓲 hxP).symm
      refine ⟨p' ++ [x], n', SP, SP_allow, aP, SN, SN', aN,
        ?_, ?_, hn'nd, hn'fs, ?_, ?_, htrN⟩
      · rw [𝔮]; exact ⟨hp'nd, 𝔹 x, fun a ha b hb => by
          simp only [𝓮] at hb; subst hb; exact fun h => hx_not_p' (h ▸ ha)⟩
      · simp [hp'fs, 𝕂 hxP]
      · intro a b ha hb hfull
        simp only [𝕈, 𝔴] at ha hfull
        by_cases ha_top : a = p'.length + 1
        · subst ha_top
          have hb_lt : b < n'.length := by omega
          have htake : (p' ++ [x]).take (p'.length + 1) = p' ++ [x] := 𝔰 (by simp)
          rw [htake, 𝓯, 𝔙, hp'sum]
          have hlt := hsum_neg n' (fun y hy => hNneg y (hn'fs ▸ 𝒬.mpr hy)) b hb_lt
          rw [hn'sum] at hlt
          omega
        · have ha_le : a ≤ p'.length := by omega
          rw [𝓷 ha_le]
          by_cases htop' : a = p'.length ∧ b = n'.length
          · rw [htop'.1, htop'.2, 𝓼, 𝓼, hp'sum, hn'sum]
            omega
          · exact hvalid' a b ha_le hb (by tauto)
      · refine ⟨rfl, by rw [hPcard_succ]; exact hSP'end, ?_, ?_, ?_⟩
        · intro t ht
          cases t with
          | zero =>
            simp only [𝖉, one_mul, SP]
            have hlen_eq : (p' ++ [x]).length = P.card := by simp [hp'len, hPcard_succ]
            rw [← hlen_eq, 𝓼, 𝓯, 𝔙, hp'sum]
            dsimp only [π]; omega
          | succ t =>
            have hsub_eq : P.card - (t + 1) = (P.erase x).card - t := by omega
            rw [hsub_eq, 𝓷 (by omega)]
            exact hSP'sum t (by omega)
        · intro t ht
          cases t with
          | zero =>
            refine ⟨hxP', 𝔗 _ _, by simp [SP, aP, hSP'0], ?_⟩
            dsimp only [SP, SP_allow, P']
            by_cases hm : π + δ + ν ∈ P
            · have := 𝓲 hm; omega
            · rw [𝓍 hm]; omega
          | succ t => exact hSP'step t (by omega)
        · intro t ht
          cases t with
          | zero => exact hgreedy_x
          | succ t => exact hSP'gr t (by omega)
    · have hNne : N.Nonempty := by
        by_contra hNe
        rw [𝔓] at hNe
        have hPne : P.Nonempty := 𝓗.mp (by rw [hNe, 𝕊] at hsz; omega)
        have hπ : 0 ≤ π := 𝕣 fun x hx => le_of_lt (hPpos x hx)
        have hν : ν = 0 := by simp [ν, hNe]
        exact hbranch ⟨by omega, hPne⟩
      have hcond : P = ∅ ∨ π + δ + ν < 0 := by
        by_cases hPe : P = ∅
        · exact Or.inl hPe
        · right
          have hPne : P.Nonempty := 𝓸.mpr hPe
          by_contra hge; push Not at hge; exact hbranch ⟨hge, hPne⟩
      let N' := (N.erase (δ + ν)).erase (π + δ + ν)
      have hN'ne : N'.Nonempty := by
        rcases hcond with hPe | hlt_all
        · have hπ0 : π = 0 := by simp [π, hPe]
          have hN'_eq : N' = N.erase (δ + ν) := by simp [N', hπ0]
          rw [hN'_eq]
          by_cases hN1 : N.card = 1
          · obtain ⟨y, rfl⟩ := 𝔋.mp hN1
            have hνy : ν = y := by simp [ν]
            exact ⟨y, 𝒾.mpr ⟨by omega, 𝓿 y⟩⟩
          · have hN2 : 2 ≤ N.card := by have := hNne.card_pos; omega
            rw [← 𝓗]
            by_cases hm : δ + ν ∈ N
            · rw [𝒿 hm]; omega
            · rw [𝓍 hm]; omega
        · by_cases hN3 : 3 ≤ N.card
          · rw [← 𝓗]
            have h1 : N.card - 1 ≤ (N.erase (δ + ν)).card := by
              by_cases hm : δ + ν ∈ N
              · rw [𝒿 hm]
              · rw [𝓍 hm]; omega
            have h2 : (N.erase (δ + ν)).card - 1 ≤ N'.card := by
              dsimp only [N']
              by_cases hm : π + δ + ν ∈ N.erase (δ + ν)
              · rw [𝒿 hm]
              · rw [𝓍 hm]; omega
            omega
          · by_cases hN2 : N.card = 2
            · obtain ⟨y₁, y₂, hne12, rfl⟩ := İ.mp hN2
              have hν12 : ν = y₁ + y₂ := by simp [ν, hne12]
              have hnot_mem : δ + ν ∉ ({y₁, y₂} : Finset ℤ) := by
                intro hm
                rcases 𝒵.mp hm with h1 | h2
                · exact hδ_notN y₂ (by simp) (by omega)
                · rw [𝓩] at h2
                  exact hδ_notN y₁ (by simp) (by omega)
              have her1 : ({y₁, y₂} : Finset ℤ).erase (δ + ν) = {y₁, y₂} := 𝓍 hnot_mem
              dsimp only [N']
              rw [her1, ← 𝓗]
              by_cases hm : π + δ + ν ∈ ({y₁, y₂} : Finset ℤ)
              · rw [𝒿 hm, 𝖝 hne12]; omega
              · rw [𝓍 hm, 𝖝 hne12]; omega
            · have hN1 : N.card = 1 := by have := hNne.card_pos; omega
              obtain ⟨y, rfl⟩ := 𝔋.mp hN1
              have hνy : ν = y := by simp [ν]
              have hπ_nn : 0 ≤ π := 𝕣 fun x hx => le_of_lt (hPpos x hx)
              exact ⟨y, 𝒾.mpr ⟨by omega, 𝒾.mpr ⟨by omega, 𝓿 y⟩⟩⟩
      let YmNeg : Fin K → Finset ℤ := fun j => (Ym j).image (-·)
      have hN'neg_ne : (N'.image (-·)).Nonempty := hN'ne.image (-·)
      obtain ⟨a, ha_mem, hgreedy_a⟩ := exists_greedy_pick_pos YmNeg (-ν) (N'.image (-·)) hN'neg_ne
      rcases 𝒠.mp ha_mem with ⟨y, hyN', hay⟩
      have hy_ne2 : y ≠ π + δ + ν := (𝒾.mp hyN').1
      have hy_er1 : y ∈ N.erase (δ + ν) := (𝒾.mp hyN').2
      have hy_ne1 : y ≠ δ + ν := (𝒾.mp hy_er1).1
      have hyN : y ∈ N := (𝒾.mp hy_er1).2
      have hNcard_pos : 0 < N.card := hNne.card_pos
      have hcard_er : P.card + (N.erase y).card = k := by
        rw [𝒿 hyN]; omega
      have hδ_notSumN' : P.Nonempty → δ ≠ -(∑ z ∈ N.erase y, z) := by
        intro _
        have hsum_er : ∑ z ∈ N.erase y, z = ν - y := by
          have := 𝓓 N (fun z => z) hyN; dsimp only [ν]; omega
        rw [hsum_er]; omega
      obtain ⟨p', n', SP, SP', aP, SN', SN'', aN',
        hp'nd, hp'fs, hn'nd, hn'fs, hvalid', htrP, htrN'⟩ :=
        ih P (N.erase y) hcard_er hPpos
          (fun z hz => hNneg z (𝓻 hz))
          (fun z hz => hδ_notN z (𝓻 hz))
          hδ_notSumN'
      rcases htrN' with ⟨hSN'0, hSN'end, hSN'sum, hSN'step, hSN'gr⟩
      have hy_not_n' : y ∉ n' := by
        intro hm; have : y ∈ n'.toFinset := 𝒬.mpr hm
        rw [hn'fs] at this; exact (𝕀 y N) this
      have hn'len : n'.length = (N.erase y).card := by
        rw [← hn'fs, 𝒲 hn'nd]
      have hp'sum : p'.sum = π := by
        dsimp only [π]; rw [← hp'fs, 𝓶 _ hp'nd]; simp
      have hn'sum : n'.sum = ν - y := by
        have h1 : n'.sum = ∑ z ∈ N.erase y, z := by rw [← hn'fs, 𝓶 _ hn'nd]; simp
        have h2 := 𝓓 N (fun z => z) hyN
        dsimp only [ν]; linarith
      let SN : ℕ → Finset ℤ := fun t => match t with | 0 => N.image (-·) | t + 1 => SN' t
      let SN_allow : ℕ → Finset ℤ := fun t => match t with | 0 => N'.image (-·) | t + 1 => SN'' t
      let aN : ℕ → ℤ := fun t => match t with | 0 => a | t + 1 => aN' t
      have hneg_inj : 𝓀 (fun z : ℤ => -z) := neg_injective
      have hNc_img : (N.image (-·)).card = N.card := 𝒦 _ hneg_inj
      have hNerc_img : ((N.erase y).image (-·)).card = (N.erase y).card := 𝒦 _ hneg_inj
      have hNcard_succ : N.card = (N.erase y).card + 1 := (𝓲 hyN).symm
      have hsum_neg_img : ∑ z ∈ N.image (-·), z = -ν := by
        rw [𝓑 (fun u _ v _ e => hneg_inj e), 𝔈]
      have her_neg_img : (N.image (-·)).erase a = (N.erase y).image (-·) := by
        ext z; simp only [𝒾, 𝒠]
        constructor
        · rintro ⟨hza, w, hwN, rfl⟩
          exact ⟨w, ⟨fun hwy => hza (by rw [← hay, hwy]), hwN⟩, rfl⟩
        · rintro ⟨w, ⟨hwy, hwN⟩, rfl⟩
          exact ⟨fun heq => hwy (hneg_inj (heq.trans hay.symm)), w, hwN, rfl⟩
      refine ⟨p', n' ++ [y], SP, SP', aP, SN, SN_allow, aN,
        hp'nd, hp'fs, ?_, ?_, ?_, htrP, ?_⟩
      · rw [𝔮]; exact ⟨hn'nd, 𝔹 y, fun u hu v hv => by
          simp only [𝓮] at hv; subst hv; exact fun h => hy_not_n' (h ▸ hu)⟩
      · simp [hn'fs, 𝕂 hyN]
      · intro a b ha hb hfull
        simp only [𝕈, 𝔴] at hb hfull
        by_cases hb_top : b = n'.length + 1
        · subst hb_top
          have ha_lt : a < p'.length := by omega
          rcases hcond with hPe | hlt_all
          · exfalso
            have hp'0 : p'.length = 0 := by
              have := 𝒲 hp'nd; rw [hp'fs, hPe] at this; simp at this; exact this.symm
            omega
          · have htake : (n' ++ [y]).take (n'.length + 1) = n' ++ [y] := 𝔰 (by simp)
            rw [htake, 𝓯, 𝔙, hn'sum]
            have hlt := hsum_pos p' (fun x hx => hPpos x (hp'fs ▸ 𝒬.mpr hx)) a ha_lt
            rw [hp'sum] at hlt
            omega
        · have hb_le : b ≤ n'.length := by omega
          rw [𝓷 hb_le]
          by_cases htop' : a = p'.length ∧ b = n'.length
          · rw [htop'.1, htop'.2, 𝓼, 𝓼, hp'sum, hn'sum]
            omega
          · exact hvalid' a b ha hb_le (by tauto)
      · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · rw [hNc_img, hNcard_succ]; simpa [SN, hNerc_img] using hSN'end
        · intro t ht
          rw [hNc_img] at ht ⊢
          cases t with
          | zero =>
            simp only [𝖉, neg_one_mul, SN, hsum_neg_img]
            have hlen_eq : (n' ++ [y]).length = N.card := by simp [hn'len, hNcard_succ]
            rw [← hlen_eq, 𝓼, 𝓯, 𝔙, hn'sum]
            omega
          | succ t =>
            have hsub_eq : N.card - (t + 1) = (N.erase y).card - t := by omega
            rw [hsub_eq, 𝓷 (by omega)]
            simpa [SN, hNerc_img] using hSN'sum t (by omega)
        · intro t ht
          rw [hNc_img] at ht
          cases t with
          | zero =>
            refine ⟨ha_mem, Ĩ (Subset.trans (𝔗 _ _) (𝔗 _ _)),
              by simp [SN, aN, hSN'0, her_neg_img], ?_⟩
            simp only [SN, SN_allow, 𝒦 _ hneg_inj]
            have h1 : N.card ≤ (N.erase (δ + ν)).card + 1 := by
              by_cases hm : δ + ν ∈ N
              · have := 𝓲 hm; omega
              · rw [𝓍 hm]; omega
            have h2 : (N.erase (δ + ν)).card ≤ N'.card + 1 := by
              dsimp only [N']
              by_cases hm : π + δ + ν ∈ N.erase (δ + ν)
              · have := 𝓲 hm; omega
              · rw [𝓍 hm]; omega
            omega
          | succ t => exact hSN'step t (by rw [hNerc_img]; omega)
        · intro t ht
          rw [hNc_img] at ht
          cases t with
          | zero => simpa only [SN, SN_allow, aN, hsum_neg_img, YmNeg] using hgreedy_a
          | succ t => exact hSN'gr t (by rw [hNerc_img]; omega)

lemma greedy_pos_delta {K : ℕ} (Yp Ym : Fin K → Finset ℤ)
    (P N : Finset ℤ) (δ : ℤ)
    (hPpos : ∀ x ∈ P, 0 < x) (hNneg : ∀ y ∈ N, y < 0)
    (hδ_pos : 0 < δ) (hδ_notN : ∀ y ∈ N, δ ≠ -y)
    (hδ_notSumN : P.Nonempty → δ ≠ -(∑ y ∈ N, y)) :
    ∃ (p n : List ℤ),
      p.Nodup ∧ p.toFinset = P ∧ n.Nodup ∧ n.toFinset = N ∧
      (∀ a b : ℕ, a ≤ p.length → b ≤ n.length →
        (a ≠ p.length ∨ b ≠ n.length) →
        (p.take a).sum + δ + (n.take b).sum ≠ 0) ∧
      (∀ (j : Fin K) (L : ℕ), 0 < L →
        ((𝒱 (p.length + 1)).filter fun a => (p.take a).sum ∈ Yp j).card ≤
          (Yp j).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < j), (Yp i).card) ∧
      (∀ (j : Fin K) (L : ℕ), 0 < L →
        ((𝒱 (n.length + 1)).filter fun b => (n.take b).sum ∈ Ym j).card ≤
          (Ym j).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < j), (Ym i).card) := by
  classical
  obtain ⟨p, n, SP, SP', aP, SN, SN', aN,
    hpnd, hpfs, hnnd, hnfs, hvalid, htrP, htrN⟩ :=
    greedy_pos_delta_aux Yp Ym δ hδ_pos (P.card + N.card) P N rfl hPpos hNneg hδ_notN hδ_notSumN
  rcases htrP with ⟨hSP0, hSPend, hSPsum, hSPstep, hSPgr⟩
  rcases htrN with ⟨hSN0, hSNend, hSNsum, hSNstep, hSNgr⟩
  have hplen : p.length = P.card := by rw [← hpfs, 𝒲 hpnd]
  have hnlen : n.length = N.card := by rw [← hnfs, 𝒲 hnnd]
  have hNc_img : (N.image (-·)).card = N.card := 𝒦 _ neg_injective
  refine ⟨p, n, hpnd, hpfs, hnnd, hnfs, hvalid, ?_, ?_⟩
  · intro j L hL
    have hP_ab := avoid_bound_pos Yp SP SP' aP (by rw [hSP0]; exact hPpos) hSPstep hSPend hSPgr j L hL
    have heq_card : ((𝒱 (p.length + 1)).filter fun a => (p.take a).sum ∈ Yp j).card =
        ((𝒱 (P.card + 1)).filter fun t => (∑ x ∈ SP t, x) ∈ Yp j).card := by
      refine 𝓨 (fun a _ => P.card - a) ?_ ?_ ?_
      · intro a ha
        rw [𝒜, 𝒣] at ha ⊢
        refine ⟨by omega, ?_⟩
        have h1 := hSPsum (P.card - a) (by omega)
        have hsub : P.card - (P.card - a) = a := by omega
        rw [hsub, one_mul] at h1
        rw [← h1]; exact ha.2
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := 𝒣.mp (𝒜.mp ha₁).1
        have h2 := 𝒣.mp (𝒜.mp ha₂).1
        omega
      · intro t ht
        rw [𝒜, 𝒣] at ht
        refine ⟨P.card - t, 𝒜.mpr ⟨𝒣.mpr (by omega), ?_⟩, by omega⟩
        have h1 := hSPsum t (by omega)
        rw [one_mul] at h1
        rw [h1]; exact ht.2
    rw [heq_card]; exact hP_ab
  · intro j L hL
    have hSN0_pos : ∀ x ∈ SN 0, 0 < x := by
      rw [hSN0]; intro x hx; rcases 𝒠.mp hx with ⟨y, hy, rfl⟩
      have := hNneg y hy; omega
    rw [hNc_img] at hSNend hSNsum hSNstep hSNgr
    have hN_ab := avoid_bound_pos (fun i => (Ym i).image (-·)) SN SN' aN hSN0_pos hSNstep hSNend hSNgr j L hL
    have hcard_neg : ∀ i : Fin K, ((Ym i).image (-·)).card = (Ym i).card := fun i => 𝒦 _ neg_injective
    simp only [hcard_neg] at hN_ab
    have heq_card : ((𝒱 (n.length + 1)).filter fun b => (n.take b).sum ∈ Ym j).card =
        ((𝒱 (N.card + 1)).filter fun t => (∑ x ∈ SN t, x) ∈ (Ym j).image (-·)).card := by
      refine 𝓨 (fun b _ => N.card - b) ?_ ?_ ?_
      · intro b hb
        rw [𝒜, 𝒣] at hb ⊢
        refine ⟨by omega, ?_⟩
        have h1 := hSNsum (N.card - b) (by omega)
        have hsub : N.card - (N.card - b) = b := by omega
        rw [hsub, neg_one_mul] at h1
        rw [← h1]
        exact 𝒰 _ hb.2
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := 𝒣.mp (𝒜.mp hb₁).1
        have h2 := 𝒣.mp (𝒜.mp hb₂).1
        omega
      · intro t ht
        rw [𝒜, 𝒣] at ht
        refine ⟨N.card - t, 𝒜.mpr ⟨𝒣.mpr (by omega), ?_⟩, by omega⟩
        rcases 𝒠.mp ht.2 with ⟨z, hz, hzeq⟩
        have h1 := hSNsum t (by omega)
        rw [neg_one_mul] at h1
        have : (n.take (N.card - t)).sum = z := by omega
        rw [this]; exact hz
    rw [heq_card]; exact hN_ab



lemma pow_le_choose_mul_pow (N r : ℕ) (hr : r ≤ N) : N ^ r ≤ N.choose r * r ^ r := by
  have hprod : ∏ j ∈ 𝒱 r, (N * (r - j)) ≤ ∏ j ∈ 𝒱 r, ((N - j) * r) := by
    refine Ģ fun j hj => ?_
    have hjlt : j < r := 𝒣.mp hj
    have h1 : N * (r - j) = N * r - N * j := Nat.mul_sub_left_distrib N r j
    have h2 : (N - j) * r = N * r - j * r := Nat.mul_sub_right_distrib N j r
    have h3 : j * r ≤ N * j := by nlinarith
    have h4 : N * j ≤ N * r := 𝒨 N (le_of_lt hjlt)
    omega
  have hlhs : ∏ j ∈ 𝒱 r, (N * (r - j)) = N ^ r * r.factorial := by
    rw [𝕹, 𝖗, 𝓠]
    congr 1
    clear hprod hr N
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Ġ]
      simp only [𝖉, Nat.succ_sub_succ_eq_sub]
      rw [ih, 𝖞, mul_comm]
  have hrhs : ∏ j ∈ 𝒱 r, ((N - j) * r) = N.choose r * r.factorial * r ^ r := by
    rw [𝕹, 𝖗, 𝓠]
    congr 1
    rw [mul_comm (N.choose r), ← Nat.descFactorial_eq_factorial_mul_choose]
    clear hprod hlhs
    induction r with
    | zero => simp
    | succ k ih =>
      rw [ġ, Nat.descFactorial_succ, ih (by omega), mul_comm]
  rw [hlhs, hrhs] at hprod
  have hfac_pos : 0 < r.factorial := 𝔲 r
  have hprod' : N ^ r * r.factorial ≤ (N.choose r * r ^ r) * r.factorial := by
    linarith
  exact 𝓒 hprod' hfac_pos

lemma choose_le_choose_middle {N K k : ℕ} (h1 : K ≤ k) (h2 : k ≤ N - K) :
    N.choose K ≤ N.choose k := by
  have hinc : ∀ a b, a ≤ b → 2 * b ≤ N + 1 → N.choose a ≤ N.choose b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_refl _
    | @step m hm ih =>
      have hprev := ih (by omega)
      have hstep : N.choose m ≤ N.choose (m + 1) := by
        have hrel := 𝕌 N m
        have hle : m + 1 ≤ N - m := by omega
        have hmul : N.choose m * (m + 1) ≤ N.choose m * (N - m) := 𝒨 _ hle
        rw [← hrel] at hmul
        exact 𝓒 hmul (by omega)
      exact le_trans hprev hstep
  by_cases hmid : 2 * k ≤ N + 1
  · exact hinc K k h1 hmid
  · have hsym : N.choose k = N.choose (N - k) := (Nat.choose_symm (by omega)).symm
    rw [hsym]
    exact hinc K (N - k) (by omega) (by omega)

lemma card_equiv_image_eq {α : Type*} [DecidableEq α] {N : ℕ} (D U : Finset α)
    (I : Finset (Fin N)) (hND : D.card = N) (hU : U ⊆ D) (hIU : I.card = U.card) :
    (𝒝.filter fun σ : Fin N ≃ D => I.image (fun i => (σ i).val) = U).card =
      I.card.factorial * (N - I.card).factorial := by
  classical
  let S := 𝒝.filter fun σ : Fin N ≃ D => I.image (fun i => (σ i).val) = U
  let Ic : Finset (Fin N) := 𝒝.filter fun i : Fin N => i ∉ I
  let DU : Finset α := D \ U
  let T := (I ≃ U) × (Ic ≃ DU)
  have hcard_T : 𝒡 T = I.card.factorial * (N - I.card).factorial := by
    simp only [T, 𝕡]
    have hIc : Ic.card = N - I.card := by
      have := 𝔝 I
      rw [𝓉] at this
      convert this using 1
      congr 1; ext i; simp [Ic]
    have hDU : DU.card = N - I.card := by
      rw [𝓬, 𝓥.mpr hU, hND, hIU]
    have he1 : 𝒡 (I ≃ U) = I.card.factorial := by
      let e : I ≃ U := 𝓡 (by simp [hIU])
      have : 𝒡 (I ≃ U) = 𝒡 (Equiv.Perm I) := 𝓛 (Equiv.equivCongr (Equiv.refl I) e.symm)
      rw [this, 𝓫, 𝔉]
    have he2 : 𝒡 (Ic ≃ DU) = (N - I.card).factorial := by
      let e : Ic ≃ DU := 𝓡 (by simp [hIc, hDU])
      have : 𝒡 (Ic ≃ DU) = 𝒡 (Equiv.Perm Ic) := 𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm)
      rw [this, 𝓫, 𝔉, hIc]
    rw [he1, he2]
  have hbij : S.card = 𝒡 T := by
    rw [← 𝓊]
    refine 𝓨 (fun σ hσ => ?_) (fun _ _ => 𝒞 _) ?_ ?_
    · have himg : I.image (fun i => (σ i).val) = U := (𝒜.mp hσ).2
      have h1 : ∀ i : I, (σ i.val).val ∈ U := fun i => himg ▸ 𝒰 _ i.2
      have h2 : ∀ i : Ic, (σ i.val).val ∈ DU := by
        intro i
        rw [𝓂]
        refine ⟨(σ i.val).2, fun hm => ?_⟩
        rw [← himg] at hm
        rcases 𝒠.mp hm with ⟨j, hjI, hj_eq⟩
        have : j = i.val := σ.injective (Subtype.ext hj_eq)
        have hi_not : i.val ∉ I := (𝒜.mp i.2).2
        exact hi_not (this ▸ hjI)
      let f1 : I → U := fun i => ⟨(σ i.val).val, h1 i⟩
      have hf1_inj : 𝓀 f1 := fun a b hab => by
        have hval : (σ a.val).val = (σ b.val).val := congrArg (fun z : U => z.val) hab
        exact Subtype.ext (σ.injective (Subtype.ext hval))
      let e1 : I ≃ U := Equiv.ofBijective f1
        ((𝓃 f1).mpr ⟨hf1_inj, by simp [hIU]⟩)
      let f2 : Ic → DU := fun i => ⟨(σ i.val).val, h2 i⟩
      have hf2_inj : 𝓀 f2 := fun a b hab => by
        have hval : (σ a.val).val = (σ b.val).val := congrArg (fun z : DU => z.val) hab
        exact Subtype.ext (σ.injective (Subtype.ext hval))
      have hIc : Ic.card = N - I.card := by
        have := 𝔝 I; rw [𝓉] at this
        convert this using 1; congr 1; ext i; simp [Ic]
      have hDU : DU.card = N - I.card := by
        rw [𝓬, 𝓥.mpr hU, hND, hIU]
      let e2 : Ic ≃ DU := Equiv.ofBijective f2
        ((𝓃 f2).mpr ⟨hf2_inj, by simp [hIc, hDU]⟩)
      exact (e1, e2)
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      ext i
      by_cases hi : i ∈ I
      · have := congrArg (fun e => (e ⟨i, hi⟩).val) h1
        exact this
      · have hi' : i ∈ Ic := by simp [Ic, hi]
        have := congrArg (fun e => (e ⟨i, hi'⟩).val) h2
        exact this
    · intro ⟨e1, e2⟩ _
      let f : Fin N → D := fun i =>
        if hi : i ∈ I then ⟨(e1 ⟨i, hi⟩).val, hU (e1 ⟨i, hi⟩).2⟩
        else ⟨(e2 ⟨i, by simp [Ic, hi]⟩).val, (𝓂.mp (e2 ⟨i, by simp [Ic, hi]⟩).2).1⟩
      have hfinj : 𝓀 f := by
        intro a b hab
        simp only [f] at hab
        split_ifs at hab with ha hb hb
        · have hval : (e1 ⟨a, ha⟩).val = (e1 ⟨b, hb⟩).val := congrArg (fun z : D => z.val) hab
          exact congrArg Subtype.val (e1.injective (Subtype.ext hval))
        · exfalso
          have hU_mem : (e1 ⟨a, ha⟩).val ∈ U := (e1 ⟨a, ha⟩).2
          have hDU_mem : (e2 ⟨b, by simp [Ic, hb]⟩).val ∈ DU := (e2 ⟨b, by simp [Ic, hb]⟩).2
          have hval : (e1 ⟨a, ha⟩).val = (e2 ⟨b, by simp [Ic, hb]⟩).val := congrArg (fun z : D => z.val) hab
          rw [hval] at hU_mem
          exact (𝓂.mp hDU_mem).2 hU_mem
        · exfalso
          have hU_mem : (e1 ⟨b, hb⟩).val ∈ U := (e1 ⟨b, hb⟩).2
          have hDU_mem : (e2 ⟨a, by simp [Ic, ha]⟩).val ∈ DU := (e2 ⟨a, by simp [Ic, ha]⟩).2
          have hval : (e2 ⟨a, by simp [Ic, ha]⟩).val = (e1 ⟨b, hb⟩).val := congrArg (fun z : D => z.val) hab
          rw [← hval] at hU_mem
          exact (𝓂.mp hDU_mem).2 hU_mem
        · have hval : (e2 ⟨a, by simp [Ic, ha]⟩).val = (e2 ⟨b, by simp [Ic, hb]⟩).val := congrArg (fun z : D => z.val) hab
          exact congrArg Subtype.val (e2.injective (Subtype.ext hval))
      let σ : Fin N ≃ D := Equiv.ofBijective f
        ((𝓃 f).mpr ⟨hfinj, by simp [hND]⟩)
      have hσ_mem : σ ∈ S := by
        rw [𝒜]
        refine ⟨𝒞 _, ?_⟩
        ext x
        simp only [𝒠]
        constructor
        · rintro ⟨i, hi, rfl⟩
          change (f i).val ∈ U
          simp only [f, dif_pos hi]
          exact (e1 ⟨i, hi⟩).2
        · intro hxU
          let i := e1.symm ⟨x, hxU⟩
          refine ⟨i.val, i.2, ?_⟩
          change (f i.val).val = x
          simp only [f, dif_pos i.2, Subtype.coe_eta, i]
          simp
      refine ⟨σ, hσ_mem, ?_⟩
      apply Prod.ext
      · ext i; change (f i.val).val = (e1 i).val; simp [f, dif_pos i.2]
      · ext i
        have hi : i.val ∉ I := (𝒜.mp i.2).2
        change (f i.val).val = (e2 i).val; simp [f, dif_neg hi]
  rw [hbij, hcard_T]

lemma card_equiv_subsetSum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {N : ℕ} (D : Finset G) (hND : D.card = N)
    (hinj : 𝔪 (fun S : Finset G => ∑ y ∈ S, y) (D.powerset : Set (Finset G)))
    (I : Finset (Fin N)) (x : G) :
    (𝒝.filter fun σ : Fin N ≃ D => (∑ i ∈ I, (σ i).val) = x).card * N.choose I.card ≤
      N.factorial := by
  classical
  let Bad := 𝒝.filter fun σ : Fin N ≃ D => (∑ i ∈ I, (σ i).val) = x
  by_cases hne : Bad.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    let U := I.image fun i => (σ₀ i).val
    have hU_sub : U ⊆ D := by
      intro y hy; rcases 𝒠.mp hy with ⟨i, _, rfl⟩; exact (σ₀ i).2
    have hU_card : U.card = I.card := 𝓁 fun a _ b _ hab =>
      σ₀.injective (Subtype.ext hab)
    have hU_sum : ∑ y ∈ U, y = x := by
      rw [𝓑 (fun a _ b _ hab => σ₀.injective (Subtype.ext hab))]
      exact (𝒜.mp hσ₀).2
    have hBad_sub : Bad ⊆ 𝒝.filter (fun σ : Fin N ≃ D => I.image (fun i => (σ i).val) = U) := by
      intro σ hσ
      rw [𝒜]
      refine ⟨𝒞 _, ?_⟩
      let U' := I.image fun i => (σ i).val
      have hU'_sub : U' ⊆ D := by
        intro y hy; rcases 𝒠.mp hy with ⟨i, _, rfl⟩; exact (σ i).2
      have hU'_sum : ∑ y ∈ U', y = x := by
        rw [𝓑 (fun a _ b _ hab => σ.injective (Subtype.ext hab))]
        exact (𝒜.mp hσ).2
      exact hinj (𝒳.mpr (𝓆.mpr hU'_sub))
        (𝒳.mpr (𝓆.mpr hU_sub)) (hU'_sum.trans hU_sum.symm)
    have hle := 𝒤 hBad_sub
    rw [card_equiv_image_eq D U I hND hU_sub hU_card.symm] at hle
    have hI_le : I.card ≤ N := by
      calc I.card ≤ (𝒝 : Finset (Fin N)).card := 𝖍 _
        _ = N := by simp
    have hfac := Nat.choose_mul_factorial_mul_factorial hI_le
    calc Bad.card * N.choose I.card
        ≤ (I.card.factorial * (N - I.card).factorial) * N.choose I.card := 𝒥 _ hle
      _ = N.choose I.card * I.card.factorial * (N - I.card).factorial := by ring
      _ = N.factorial := hfac
  · rw [𝔓] at hne
    simp [Bad, hne]

lemma pow_le_two_mul_sub_pow {M K : ℕ} (h4 : 4 * K ^ 2 ≤ M) :
    M ^ K ≤ 2 * (M - 2 * K) ^ K := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  have hM_pos : (0 : ℚ) < M := by
    have hK1 : 1 ≤ K := 𝔚 hK0
    have : 0 < M := by nlinarith
    exact_mod_cast this
  have h2K_le : 2 * K ≤ M := by
    have hK1 : 1 ≤ K := 𝔚 hK0
    nlinarith
  have hx_ge1 : (-1 : ℚ) ≤ -((2 * (K : ℚ)) / (M : ℚ)) := by
    rw [neg_le_neg_iff, div_le_one hM_pos]
    exact_mod_cast h2K_le
  have hx_ge : (-2 : ℚ) ≤ -((2 * (K : ℚ)) / (M : ℚ)) := by linarith
  have hbern : 1 + (K : ℚ) * (-((2 * (K : ℚ)) / (M : ℚ))) ≤
      (1 + (-((2 * (K : ℚ)) / (M : ℚ)))) ^ K :=
    one_add_mul_le_pow hx_ge K
  have hhalf : (1 / 2 : ℚ) ≤ 1 + (K : ℚ) * (-((2 * (K : ℚ)) / (M : ℚ))) := by
    have h4q : (4 : ℚ) * (K : ℚ) ^ 2 ≤ (M : ℚ) := by exact_mod_cast h4
    have : (2 : ℚ) * (K : ℚ) ^ 2 / (M : ℚ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℚ) < 2)]
      linarith
    have heq : 1 + (K : ℚ) * (-((2 * (K : ℚ)) / (M : ℚ))) = 1 - (2 : ℚ) * (K : ℚ) ^ 2 / (M : ℚ) := by
      ring
    linarith
  have hcomb : (1 / 2 : ℚ) ≤ ((M - 2 * K : ℕ) : ℚ) ^ K / (M : ℚ) ^ K := by
    have hrew : 1 + (-((2 * (K : ℚ)) / (M : ℚ))) = ((M - 2 * K : ℕ) : ℚ) / (M : ℚ) := by
      rw [č h2K_le]
      field_simp [ne_of_gt hM_pos]
      push_cast; ring
    rw [hrew, div_pow] at hbern
    exact le_trans hhalf hbern
  have hMp_pos : (0 : ℚ) < (M : ℚ) ^ K := pow_pos hM_pos K
  have hq : (M : ℚ) ^ K ≤ 2 * ((M - 2 * K : ℕ) : ℚ) ^ K := by
    rw [le_div_iff₀ hMp_pos] at hcomb
    linarith
  exact_mod_cast hq

lemma permissible_partner_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m₂ K : ℕ} (T₂ : Finset G) (hT₂ : T₂.card = m₂) (h4 : 4 * K ^ 2 ≤ m₂)
    (F : Finset G) (hF : F.card ≤ K) :
    m₂.factorial ≤ 2 * (𝒝.filter fun v : Fin m₂ ≃ T₂ =>
      ∀ b : ℕ, 1 ≤ b → b ≤ K →
        (∑ j ∈ 𝒝.filter (fun j : Fin m₂ => j.val < b), (v j).val) ∉ F).card := by
  classical
  have hK_le : K ≤ m₂ := by
    by_cases hK0 : K = 0
    · omega
    · nlinarith
  let ValidPref (t : ℕ) : Finset (Fin t ↪ T₂) :=
    𝒝.filter fun f : Fin t ↪ T₂ =>
      ∀ b : ℕ, 1 ≤ b → b ≤ t →
        (∑ j ∈ 𝒝.filter (fun j : Fin t => j.val < b), (f j).val) ∉ F
  have hPref_lb : ∀ t ≤ K, (m₂ - 2 * K) ^ t ≤ (ValidPref t).card := by
    intro t ht
    induction t with
    | zero =>
      simp only [pow_zero]
      have hne : (ValidPref 0).Nonempty := by
        refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, 𝒜.mpr ⟨𝒞 _, fun b hb1 hb0 => by omega⟩⟩
      exact hne.card_pos
    | succ t ih =>
      let Ext (f : Fin t ↪ T₂) : Finset T₂ :=
        𝒝.filter fun x : T₂ =>
          (∀ j : Fin t, f j ≠ x) ∧ ((∑ j : Fin t, (f j).val) + x.val ∉ F)
      have hExt_card : ∀ f ∈ ValidPref t, m₂ - 2 * K ≤ (Ext f).card := by
        intro f _
        let used : Finset T₂ := 𝒝.image f
        let badF : Finset T₂ := 𝒝.filter fun x : T₂ => (∑ j : Fin t, (f j).val) + x.val ∈ F
        have hused_le : used.card ≤ t := by
          calc used.card ≤ (𝒝 : Finset (Fin t)).card := 𝒷
            _ = t := by simp
        have hbadF_le : badF.card ≤ K := by
          have hinj : 𝔪 (fun x : T₂ => (∑ j : Fin t, (f j).val) + x.val) (badF : Set T₂) :=
            fun a _ b _ e => Subtype.ext (add_left_cancel e)
          calc badF.card ≤ F.card := 𝒯 _ (fun x hx => (𝒜.mp hx).2) hinj
            _ ≤ K := hF
        have hsub : (𝒝 : Finset T₂) \ (used ∪ badF) ⊆ Ext f := by
          intro x hx
          rw [𝓂, 𝒸] at hx
          push Not at hx
          rw [𝒜]
          refine ⟨𝒞 _, ?_, ?_⟩
          · intro j heq; exact hx.2.1 (𝒠.mpr ⟨j, 𝒞 _, heq⟩)
          · intro hm; exact hx.2.2 (𝒜.mpr ⟨𝒞 _, hm⟩)
        have hcard_univ : (𝒝 : Finset T₂).card = m₂ := by simp [hT₂]
        have hsd := 𝓬 (s := used ∪ badF) (t := (𝒝 : Finset T₂))
        rw [𝓥.mpr (𝓭 _), hcard_univ] at hsd
        have hun := 𝓈 used badF
        have hle := 𝒤 hsub
        omega
      let mkEmb : (p : Σ _ : Fin t ↪ T₂, T₂) → (Fin (t + 1) → T₂) := fun ⟨f, x⟩ j =>
        if hj : j.val < t then f ⟨j.val, hj⟩ else x
      have hcard_step : (ValidPref t).card * (m₂ - 2 * K) ≤ (ValidPref (t + 1)).card := by
        let Dom := (ValidPref t).sigma Ext
        have hDom_ge : (ValidPref t).card * (m₂ - 2 * K) ≤ Dom.card := by
          rw [Į]
          calc (ValidPref t).card * (m₂ - 2 * K)
              = ∑ _f ∈ ValidPref t, (m₂ - 2 * K) := by rw [𝓅, smul_eq_mul]
            _ ≤ ∑ f ∈ ValidPref t, (Ext f).card := 𝒺 hExt_card
        have hmap_in : ∀ p ∈ Dom, ∃ g ∈ ValidPref (t + 1), ∀ j : Fin (t + 1), g j = mkEmb p j := by
          intro ⟨f, x⟩ hp
          rw [ĥ] at hp
          rcases hp with ⟨hf, hx⟩
          have hf_ok := (𝒜.mp hf).2
          have hx_ok := (𝒜.mp hx).2
          have hinj : 𝓀 (mkEmb ⟨f, x⟩) := by
            intro a b hab
            simp only [mkEmb] at hab
            split_ifs at hab with ha hb hb
            · have := f.injective hab; exact Fin.ext (by simpa using congrArg Fin.val this)
            · exact (hx_ok.1 ⟨a.val, ha⟩ hab).elim
            · exact (hx_ok.1 ⟨b.val, hb⟩ hab.symm).elim
            · exact Fin.ext (by omega)
          refine ⟨⟨mkEmb ⟨f, x⟩, hinj⟩, 𝒜.mpr ⟨𝒞 _, ?_⟩, fun _ => rfl⟩
          intro b hb1 hble
          by_cases hbt : b ≤ t
          · have hsum_eq : ∑ j ∈ 𝒝.filter (fun j : Fin (t + 1) => j.val < b),
                (mkEmb ⟨f, x⟩ j).val =
                ∑ j ∈ 𝒝.filter (fun j : Fin t => j.val < b), (f j).val := by
              refine 𝓏 (fun j hj => ⟨j.val, by have := (𝒜.mp hj).2; omega⟩)
                (fun j hj => by simp [(𝒜.mp hj).2])
                (fun a _ b _ e => Fin.ext (by simpa using congrArg Fin.val e))
                (fun j hj => ⟨⟨j.val, by omega⟩, by simp [(𝒜.mp hj).2], by apply Fin.ext; rfl⟩)
                (fun j hj => by
                  have hjlt : j.val < t := by have := (𝒜.mp hj).2; omega
                  simp [mkEmb, hjlt])
            dsimp only [𝕕]
            rw [hsum_eq]
            exact hf_ok b hb1 hbt
          · have hbeq : b = t + 1 := by omega
            subst hbeq
            have hfilt_all : 𝒝.filter (fun j : Fin (t + 1) => j.val < t + 1) = 𝒝 := by
              ext j; simp only [𝒜, 𝒞, true_and, iff_true]; exact j.isLt
            dsimp only [𝕕]
            rw [hfilt_all, Fin.sum_univ_castSucc]
            have hsum_cast : ∑ j : Fin t, (mkEmb ⟨f, x⟩ j.castSucc).val = ∑ j : Fin t, (f j).val := 𝒼 rfl fun j _ => by simp [mkEmb]
            have hlast : (mkEmb ⟨f, x⟩ (Fin.last t)).val = x.val := by simp [mkEmb]
            rw [hsum_cast, hlast]
            exact hx_ok.2
        have hDom_le : Dom.card ≤ (ValidPref (t + 1)).card := by
          rw [← ı]
          refine 𝒯
            (fun p : {q // q ∈ Dom} => (hmap_in p.1 p.2).choose)
            (fun p _ => (hmap_in p.1 p.2).choose_spec.1) ?_
          intro p₁ _ p₂ _ heq
          apply Subtype.ext
          have h1 := (hmap_in p₁.1 p₁.2).choose_spec.2
          have h2 := (hmap_in p₂.1 p₂.2).choose_spec.2
          dsimp only at heq
          have hmk : ∀ j : Fin (t + 1), mkEmb p₁.1 j = mkEmb p₂.1 j := fun j => by
            rw [← h1 j, ← h2 j, heq]
          rcases p₁ with ⟨⟨f₁, x₁⟩, hp₁⟩
          rcases p₂ with ⟨⟨f₂, x₂⟩, hp₂⟩
          have hf_eq : f₁ = f₂ := by
            ext j
            have := hmk j.castSucc
            simp only [mkEmb, Fin.val_castSucc, j.isLt, dite_true, Fin.eta] at this
            exact congrArg Subtype.val this
          have hx_eq : x₁ = x₂ := by
            have := hmk (Fin.last t)
            simp only [mkEmb, Fin.val_last, lt_irrefl, dite_false] at this
            exact this
          subst hf_eq; subst hx_eq; rfl
        exact le_trans hDom_ge hDom_le
      calc (m₂ - 2 * K) ^ (t + 1)
          = (m₂ - 2 * K) ^ t * (m₂ - 2 * K) := pow_succ _ _
        _ ≤ (ValidPref t).card * (m₂ - 2 * K) := 𝒥 _ (ih (by omega))
        _ ≤ (ValidPref (t + 1)).card := hcard_step
  let Good : Finset (Fin m₂ ≃ T₂) := 𝒝.filter fun v : Fin m₂ ≃ T₂ =>
    ∀ b : ℕ, 1 ≤ b → b ≤ K →
      (∑ j ∈ 𝒝.filter (fun j : Fin m₂ => j.val < b), (v j).val) ∉ F
  let Fiber (f : Fin K ↪ T₂) : Finset (Fin m₂ ≃ T₂) :=
    𝒝.filter fun v : Fin m₂ ≃ T₂ =>
      ∀ j : Fin K, v ⟨j.val, lt_of_lt_of_le j.isLt hK_le⟩ = f j
  have hFiber_sub : ∀ f ∈ ValidPref K, Fiber f ⊆ Good := by
    intro f hf v hv
    have hf_ok := (𝒜.mp hf).2
    have hv_eq := (𝒜.mp hv).2
    rw [𝒜]
    refine ⟨𝒞 _, fun b hb1 hbK => ?_⟩
    have hsum_eq : ∑ j ∈ 𝒝.filter (fun j : Fin m₂ => j.val < b), (v j).val =
        ∑ j ∈ 𝒝.filter (fun j : Fin K => j.val < b), (f j).val := by
      refine 𝓏 (fun j hj => ⟨j.val, by have := (𝒜.mp hj).2; omega⟩)
        (fun j hj => by simp [(𝒜.mp hj).2])
        (fun a _ b _ e => Fin.ext (by simpa using congrArg Fin.val e))
        (fun j hj => ⟨⟨j.val, lt_of_lt_of_le j.isLt hK_le⟩, by simp [(𝒜.mp hj).2], by apply Fin.ext; rfl⟩)
        (fun j hj => by
          have := hv_eq ⟨j.val, by have := (𝒜.mp hj).2; omega⟩
          exact congrArg Subtype.val this)
    rw [hsum_eq]
    exact hf_ok b hb1 hbK
  have hFiber_disj : 𝔾 (ValidPref K : Set (Fin K ↪ T₂)) Fiber := by
    intro f₁ _ f₂ _ hne
    dsimp only [𝖛]
    rw [𝒢]
    intro v hv1 hv2
    apply hne
    ext j
    have h1 := (𝒜.mp hv1).2 j
    have h2 := (𝒜.mp hv2).2 j
    exact congrArg Subtype.val (h1.symm.trans h2)
  have hFiber_card : ∀ f : Fin K ↪ T₂, (Fiber f).card = (m₂ - K).factorial := by
    intro f
    let Rest : Finset T₂ := 𝒝.filter fun x : T₂ => x ∉ 𝒝.image f
    have hRest_card : Rest.card = m₂ - K := by
      have himg_card : (𝒝.image f).card = K := by
        rw [𝒦 _ f.injective, 𝓊, 𝓉]
      have hRest_eq : Rest = 𝒝 \ (𝒝.image f) := by
        ext x; simp [Rest]
      rw [hRest_eq, 𝓬, 𝓥.mpr (𝓭 _), 𝓊, 𝔉, hT₂, himg_card]
    have hcard_equiv : 𝒡 (Fin (m₂ - K) ≃ Rest) = (m₂ - K).factorial := by
      let e0 : Fin (m₂ - K) ≃ Rest := 𝓡 (by simp [hRest_card])
      have : 𝒡 (Fin (m₂ - K) ≃ Rest) = 𝒡 (Equiv.Perm (Fin (m₂ - K))) := 𝓛 (Equiv.equivCongr (Equiv.refl _) e0.symm)
      rw [this, 𝓫, 𝓉]
    rw [← hcard_equiv, ← 𝓊]
    refine 𝓨
      (fun v hv => ?_)
      (fun _ _ => 𝒞 _) ?_ ?_
    · have hv_eq := (𝒜.mp hv).2
      let g : Fin (m₂ - K) → Rest := fun j =>
        ⟨v ⟨K + j.val, by omega⟩, by
          rw [𝒜]
          refine ⟨𝒞 _, fun hm => ?_⟩
          rcases 𝒠.mp hm with ⟨i, _, hi⟩
          rw [← hv_eq i] at hi
          have := v.injective hi
          have : i.val = K + j.val := congrArg Fin.val this
          omega⟩
      have hg_inj : 𝓀 g := fun a b hab => by
        have h1 : v ⟨K + a.val, by omega⟩ = v ⟨K + b.val, by omega⟩ := congrArg Subtype.val hab
        have h2 : K + a.val = K + b.val := congrArg Fin.val (v.injective h1)
        exact Fin.ext (by omega)
      exact Equiv.ofBijective g ((𝓃 g).mpr ⟨hg_inj, by simp [hRest_card]⟩)
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (𝒜.mp hv₁).2
      have h2 := (𝒜.mp hv₂).2
      ext i
      by_cases hi : i.val < K
      · have e1 := h1 ⟨i.val, hi⟩
        have e2 := h2 ⟨i.val, hi⟩
        exact congrArg Subtype.val (e1.trans e2.symm)
      · have hj : i.val - K < m₂ - K := by omega
        have := congrArg (fun e : Fin (m₂ - K) ≃ Rest => (e ⟨i.val - K, hj⟩).val.val) heq
        have hi_eq : (⟨K + (i.val - K), by omega⟩ : Fin m₂) = i := Fin.ext (by dsimp only; omega)
        simpa [hi_eq] using this
    · intro e _
      let g : Fin m₂ → T₂ := fun i =>
        if hi : i.val < K then f ⟨i.val, hi⟩ else (e ⟨i.val - K, by omega⟩).val
      have hg_inj : 𝓀 g := by
        intro a b hab
        simp only [g] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by simpa using congrArg Fin.val (f.injective hab))
        · exfalso
          have hmem : (e ⟨b.val - K, by omega⟩).val ∈ Rest := (e ⟨b.val - K, by omega⟩).2
          rw [← hab] at hmem
          exact (𝒜.mp hmem).2 (𝒰 f (𝒞 _))
        · exfalso
          have hmem : (e ⟨a.val - K, by omega⟩).val ∈ Rest := (e ⟨a.val - K, by omega⟩).2
          rw [hab] at hmem
          exact (𝒜.mp hmem).2 (𝒰 f (𝒞 _))
        · have h1 : e ⟨a.val - K, by omega⟩ = e ⟨b.val - K, by omega⟩ := Subtype.ext hab
          have h2 : a.val - K = b.val - K := congrArg Fin.val (e.injective h1)
          exact Fin.ext (by omega)
      let v : Fin m₂ ≃ T₂ := Equiv.ofBijective g
        ((𝓃 g).mpr ⟨hg_inj, by simp [hT₂]⟩)
      have hv_mem : v ∈ Fiber f := by
        rw [𝒜]
        refine ⟨𝒞 _, fun j => ?_⟩
        change g ⟨j.val, lt_of_lt_of_le j.isLt hK_le⟩ = f j
        simp [g, j.isLt]
      refine ⟨v, hv_mem, ?_⟩
      ext j
      change (g ⟨K + j.val, by omega⟩).val = (e j).val.val
      have hnot : ¬ (K + j.val < K) := by omega
      have hsub : K + j.val - K = j.val := by omega
      simp [g, hnot, hsub]
  have hGood_ge : (ValidPref K).card * (m₂ - K).factorial ≤ Good.card := by
    calc (ValidPref K).card * (m₂ - K).factorial
        = ∑ _f ∈ ValidPref K, (m₂ - K).factorial := by rw [𝓅, smul_eq_mul]
      _ = ∑ f ∈ ValidPref K, (Fiber f).card := 𝒼 rfl fun f _ => (hFiber_card f).symm
      _ = ((ValidPref K).biUnion Fiber).card := (𝕃 hFiber_disj).symm
      _ ≤ Good.card := 𝒤 (𝖇.mpr hFiber_sub)
  have hfac_le : ∀ t ≤ m₂, m₂.factorial ≤ m₂ ^ t * (m₂ - t).factorial := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : (m₂ - t).factorial = (m₂ - t) * (m₂ - (t + 1)).factorial := by
        have heq : m₂ - t = (m₂ - (t + 1)) + 1 := by omega
        rw [heq, 𝖞]
      calc m₂.factorial ≤ m₂ ^ t * (m₂ - t).factorial := ih (by omega)
        _ = m₂ ^ t * ((m₂ - t) * (m₂ - (t + 1)).factorial) := by rw [hstep]
        _ ≤ m₂ ^ t * (m₂ * (m₂ - (t + 1)).factorial) := 𝒨 _ (𝒥 _ (𝕷 m₂ t))
        _ = m₂ ^ (t + 1) * (m₂ - (t + 1)).factorial := by rw [pow_succ]; ring
  change m₂.factorial ≤ 2 * Good.card
  calc m₂.factorial
      ≤ m₂ ^ K * (m₂ - K).factorial := hfac_le K hK_le
    _ ≤ (2 * (m₂ - 2 * K) ^ K) * (m₂ - K).factorial := 𝒥 _ (pow_le_two_mul_sub_pow h4)
    _ = 2 * ((m₂ - 2 * K) ^ K * (m₂ - K).factorial) := by ring
    _ ≤ 2 * ((ValidPref K).card * (m₂ - K).factorial) := 𝒨 2 (𝒥 _ (hPref_lb K (le_refl K)))
    _ ≤ 2 * Good.card := 𝒨 2 hGood_ge

lemma markov_orbit_avg {Ω H : Type*} [Fintype Ω] [Fintype H]
    (act : H → Ω ≃ Ω) (bad : Ω → Prop) [DecidablePred bad]
    (hbad : 16 * (𝒝.filter bad).card ≤ 𝒡 Ω) :
    4 * (𝒝.filter fun ω : Ω =>
      4 * (𝒝.filter fun h : H => ¬ bad (act h ω)).card < 3 * 𝒡 H).card ≤ 𝒡 Ω := by
  classical
  let badOrb (ω : Ω) : ℕ := (𝒝.filter fun h : H => bad (act h ω)).card
  have hsum : ∑ ω : Ω, badOrb ω = 𝒡 H * (𝒝.filter bad).card := by
    simp only [badOrb, 𝔃]
    rw [ě]
    have hinner : ∀ h : H, ∑ ω : Ω, (if bad (act h ω) then 1 else 0) = (𝒝.filter bad).card := by
      intro h
      rw [← 𝔃]
      refine 𝓨 (fun ω _ => act h ω)
        (fun ω hω => by simp [(𝒜.mp hω).2])
        (fun a _ b _ e => (act h).injective e)
        (fun ω hω => ⟨(act h).symm ω, by simp [(𝒜.mp hω).2], by simp⟩)
    rw [𝒼 rfl fun h _ => hinner h, 𝓅, 𝓊, smul_eq_mul, 𝔃]
  let S := 𝒝.filter fun ω : Ω =>
    4 * (𝒝.filter fun h : H => ¬ bad (act h ω)).card < 3 * 𝒡 H
  have hS_lb : ∀ ω ∈ S, 𝒡 H ≤ 4 * badOrb ω := by
    intro ω hω
    have hlt := (𝒜.mp hω).2
    have htot : badOrb ω + (𝒝.filter fun h : H => ¬ bad (act h ω)).card = 𝒡 H := by
      have hdisj : Disjoint (𝒝.filter fun h : H => bad (act h ω))
          (𝒝.filter fun h : H => ¬ bad (act h ω)) := by
        rw [𝓘]; intro h _ h1 h2; exact h2 h1
      have hun : (𝒝.filter fun h : H => bad (act h ω)) ∪
          (𝒝.filter fun h : H => ¬ bad (act h ω)) = 𝒝 := by
        ext h; simp [em]
      rw [← 𝓪 hdisj, hun, 𝓊]
    omega
  have h1 : S.card * 𝒡 H ≤ 4 * ∑ ω : Ω, badOrb ω := by
    calc S.card * 𝒡 H = ∑ _ω ∈ S, 𝒡 H := by rw [𝓅, smul_eq_mul]
      _ ≤ ∑ ω ∈ S, 4 * badOrb ω := 𝒺 hS_lb
      _ = 4 * ∑ ω ∈ S, badOrb ω := by rw [𝔘]
      _ ≤ 4 * ∑ ω : Ω, badOrb ω := 𝒨 4 (𝕤 fun _ => 𝔇 _)
  rw [hsum] at h1
  by_cases hH0 : 𝒡 H = 0
  · have hSe : S = ∅ := by
      ext ω; simp only [S, 𝒜, 𝒞, true_and, hH0, mul_zero,
        Nat.not_lt_zero, 𝓣]
    change 4 * S.card ≤ 𝒡 Ω
    rw [hSe]; simp
  · have hHpos : 0 < 𝒡 H := 𝔚 hH0
    have h2 : 4 * S.card * 𝒡 H ≤ 𝒡 Ω * 𝒡 H := by
      calc 4 * S.card * 𝒡 H = 4 * (S.card * 𝒡 H) := by ring
        _ ≤ 4 * (4 * (𝒡 H * (𝒝.filter bad).card)) := 𝒨 4 h1
        _ = (16 * (𝒝.filter bad).card) * 𝒡 H := by ring
        _ ≤ 𝒡 Ω * 𝒡 H := 𝒥 _ hbad
    exact 𝓒 h2 hHpos



lemma sum_choose_le_two_mul {m K : ℕ} (h3600 : 3600 * K ^ 2 ≤ m) :
    ∀ t ≤ K, ∑ i ∈ 𝒱 t, (2 * m).choose (i + 1) ≤ 2 * (2 * m).choose t := by
  have hstep : ∀ i < K, 2 * (2 * m).choose i ≤ (2 * m).choose (i + 1) := by
    intro i hi
    have hrel := 𝕌 (2 * m) i
    have hle : 2 * (i + 1) ≤ 2 * m - i := by
      have h3K : 3 * K ≤ 2 * m := by nlinarith
      omega
    have hmul : (2 * (2 * m).choose i) * (i + 1) ≤ (2 * m).choose (i + 1) * (i + 1) := by
      rw [hrel]
      have : 2 * (2 * m).choose i * (i + 1) = (2 * m).choose i * (2 * (i + 1)) := by ring
      rw [this]
      exact 𝒨 _ hle
    exact 𝓒 hmul (by omega)
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Ę]
    have h1 := ih (by omega)
    have h2 := hstep t (by omega)
    omega

lemma card_powerset_le_K {α : Type*} [DecidableEq α] (Q : Finset α) (K : ℕ) :
    (Q.powerset.filter fun J => J.card ≤ K).card ≤ (Q.card + 1) ^ K := by
  classical
  let Dom := Q.powerset.filter fun J => J.card ≤ K
  have hcard_cod : 𝒡 (Fin K → Option Q) = (Q.card + 1) ^ K := by
    simp [ē, 𝔉]
  rw [← hcard_cod, ← 𝓊]
  let encode : Finset α → (Fin K → Option Q) := fun J i =>
    if h : i.val < J.toList.length then
      if hm : J.toList[i.val]'h ∈ Q then some ⟨J.toList[i.val]'h, hm⟩ else none
    else none
  refine 𝒯 encode (fun _ _ => 𝒞 _) ?_
  intro J₁ hJ₁ J₂ hJ₂ heq
  have hJ₁_sub : J₁ ⊆ Q := 𝓆.mp (𝒜.mp hJ₁).1
  have hJ₁_card : J₁.card ≤ K := (𝒜.mp hJ₁).2
  have hJ₂_sub : J₂ ⊆ Q := 𝓆.mp (𝒜.mp hJ₂).1
  have hJ₂_card : J₂.card ≤ K := (𝒜.mp hJ₂).2
  have hmem_iff : ∀ (J : Finset α), J ⊆ Q → J.card ≤ K →
      ∀ x : α, x ∈ J ↔ ∃ (i : Fin K) (hx : x ∈ Q), encode J i = some ⟨x, hx⟩ := by
    intro J hJQ hJK x
    constructor
    · intro hxJ
      have hxl : x ∈ J.toList := 𝔐.mpr hxJ
      obtain ⟨idx, hidx, hget⟩ := 𝔖.mp hxl
      have hlen : J.toList.length = J.card := 𝕘 J
      refine ⟨⟨idx, by omega⟩, hJQ hxJ, ?_⟩
      simp only [encode, dif_pos hidx, hget, dif_pos (hJQ hxJ)]
    · rintro ⟨i, hxQ, hsome⟩
      dsimp only [encode] at hsome
      split_ifs at hsome with h1 h2
      · have hval : J.toList[i.val]'h1 = x := by
          have := Option.some.inj hsome
          exact congrArg Subtype.val this
        rw [← hval]
        exact 𝔐.mp (𝒽 h1)
  ext x
  rw [hmem_iff J₁ hJ₁_sub hJ₁_card x, hmem_iff J₂ hJ₂_sub hJ₂_card x, heq]

lemma lemma_2_5_bad_count {k m K : ℕ} (_hk : 2 ≤ k) (hm : 99999 ≤ m) (hK : 50 ≤ K)
    (h3600 : 3600 * K ^ 2 ≤ m)
    (D : Finset (ZMod k)) (_hD_card : D.card = 2 * m)
    (_hD_inj : 𝔪 (fun S : Finset (ZMod k) => ∑ y ∈ S, y) (D.powerset : Set (Finset (ZMod k))))
    (h_choose_mid : ∀ {N K' k' : ℕ}, K' ≤ k' → k' ≤ N - K' → N.choose K' ≤ N.choose k')
    (h_anti : ∀ (I : Finset (Fin (2 * m))) (x : ZMod k),
      (𝒝.filter fun σ : Fin (2 * m) ≃ D => (∑ i ∈ I, (σ i).val) = x).card *
        (2 * m).choose I.card ≤ (2 * m).factorial)
    (center : ZMod k → ℤ) (hcenter_inj : 𝓀 center)
    (idx : Fin K → Finset (Fin (2 * m))) (hidx_card : ∀ r : Fin K, (idx r).card = r.val + 1)
    (fp fn : ZMod k → ZMod k) (hfp_inj : 𝓀 fp) (hfn_inj : 𝓀 fn)
    (IS_p IS_n : Finset ℤ) (Yp Ym : Fin K → Finset ℤ)
    (hYp_card : ∀ r : Fin K, (Yp r).card ≤ 2 * (2 * m).choose (r.val + 1))
    (hYm_card : ∀ r : Fin K, (Ym r).card ≤ 2 * (2 * m).choose (r.val + 1))
    (hYp_cov : ∀ (r : Fin K) (S : Finset (ZMod k)), S ⊆ D → S.card = r.val + 1 →
      center (fp (∑ x ∈ S, x)) ∈ Yp r)
    (hYm_cov : ∀ (r : Fin K) (S : Finset (ZMod k)), S ⊆ D → S.card = r.val + 1 →
      center (fn (∑ x ∈ S, x)) ∈ Ym r)
    (hYp_avoid : ∀ (r : Fin K) (L : ℕ), 0 < L →
      (IS_p ∩ Yp r).card ≤ (Yp r).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < r), (Yp i).card)
    (hYm_avoid : ∀ (r : Fin K) (L : ℕ), 0 < L →
      (IS_n ∩ Ym r).card ≤ (Ym r).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < r), (Ym i).card) :
    16 * (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
      ∃ r : Fin K, center (fp (∑ i ∈ idx r, (σ i).val)) ∈ IS_p ∨
                   center (fn (∑ i ∈ idx r, (σ i).val)) ∈ IS_n).card ≤ (2 * m).factorial := by
  classical
  have hside : ∀ (IS : Finset ℤ) (Y : Fin K → Finset ℤ) (f : ZMod k → ZMod k), 𝓀 f →
      (∀ r : Fin K, (Y r).card ≤ 2 * (2 * m).choose (r.val + 1)) →
      (∀ (r : Fin K) (S : Finset (ZMod k)), S ⊆ D → S.card = r.val + 1 → center (f (∑ x ∈ S, x)) ∈ Y r) →
      (∀ (r : Fin K) (L : ℕ), 0 < L →
        (IS ∩ Y r).card ≤ (Y r).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < r), (Y i).card) →
      32 * (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
        ∃ r : Fin K, center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS).card ≤ (2 * m).factorial := by
    intro IS Y f hf_inj hY_card hY_cov hY_avoid
    let BadR (r : Fin K) : Finset (Fin (2 * m) ≃ D) :=
      𝒝.filter fun σ : Fin (2 * m) ≃ D => center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS
    have hBadR_mul : ∀ r : Fin K, (BadR r).card * (2 * m).choose (r.val + 1) ≤
        (IS ∩ Y r).card * (2 * m).factorial := by
      intro r
      have hcov : BadR r ⊆ (IS ∩ Y r).biUnion fun z =>
          𝒝.filter fun σ : Fin (2 * m) ≃ D => center (f (∑ i ∈ idx r, (σ i).val)) = z := by
        intro σ hσ
        have hinIS : center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS := (𝒜.mp hσ).2
        let S := (idx r).image fun i => (σ i).val
        have hS_sub : S ⊆ D := by
          intro x hx; rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact (σ i).2
        have hS_card : S.card = r.val + 1 := by
          rw [𝓁 (fun a _ b _ e => σ.injective (Subtype.ext e)), hidx_card r]
        have hS_sum : ∑ x ∈ S, x = ∑ i ∈ idx r, (σ i).val := 𝓑 (fun a _ b _ e => σ.injective (Subtype.ext e))
        have hinY : center (f (∑ i ∈ idx r, (σ i).val)) ∈ Y r := by
          rw [← hS_sum]; exact hY_cov r S hS_sub hS_card
        exact 𝓇.mpr ⟨_, 𝔁.mpr ⟨hinIS, hinY⟩,
          𝒜.mpr ⟨𝒞 _, rfl⟩⟩
      have hfiber : ∀ z ∈ IS ∩ Y r,
          (𝒝.filter fun σ : Fin (2 * m) ≃ D => center (f (∑ i ∈ idx r, (σ i).val)) = z).card *
            (2 * m).choose (r.val + 1) ≤ (2 * m).factorial := by
        intro z _
        let Fz := 𝒝.filter fun σ : Fin (2 * m) ≃ D => center (f (∑ i ∈ idx r, (σ i).val)) = z
        by_cases hne : Fz.Nonempty
        · obtain ⟨σ₀, hσ₀⟩ := hne
          let x₀ := ∑ i ∈ idx r, (σ₀ i).val
          have hsub : Fz ⊆ 𝒝.filter fun σ : Fin (2 * m) ≃ D => (∑ i ∈ idx r, (σ i).val) = x₀ := by
            intro σ hσ
            have h1 : center (f (∑ i ∈ idx r, (σ i).val)) = z := (𝒜.mp hσ).2
            have h2 : center (f x₀) = z := (𝒜.mp hσ₀).2
            exact 𝒜.mpr ⟨𝒞 _, hf_inj (hcenter_inj (h1.trans h2.symm))⟩
          have hle := 𝒤 hsub
          have ha := h_anti (idx r) x₀
          rw [hidx_card r] at ha
          exact le_trans (𝒥 _ hle) ha
        · rw [𝔓] at hne
          change Fz.card * _ ≤ _; rw [hne]; simp
      calc (BadR r).card * (2 * m).choose (r.val + 1)
          ≤ ((IS ∩ Y r).biUnion fun z => 𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              center (f (∑ i ∈ idx r, (σ i).val)) = z).card * (2 * m).choose (r.val + 1) := 𝒥 _ (𝒤 hcov)
        _ ≤ (∑ z ∈ IS ∩ Y r, (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              center (f (∑ i ∈ idx r, (σ i).val)) = z).card) * (2 * m).choose (r.val + 1) := 𝒥 _ 𝓦
        _ = ∑ z ∈ IS ∩ Y r, (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              center (f (∑ i ∈ idx r, (σ i).val)) = z).card * (2 * m).choose (r.val + 1) := 𝓜 _ _ _
        _ ≤ ∑ _z ∈ IS ∩ Y r, (2 * m).factorial := 𝒺 hfiber
        _ = (IS ∩ Y r).card * (2 * m).factorial := by rw [𝓅, smul_eq_mul]
    have hBad0 : ∀ r : Fin K, r.val = 0 → 128 * (BadR r).card ≤ (2 * m).factorial := by
      intro r hr0
      have h1 := hY_avoid r 600 (by norm_num)
      have hlt_empty : (𝒝.filter (· < r)).card = 0 := by
        rw [𝓳, Ī]
        intro i hi; rw [𝒜] at hi
        have : i.val < r.val := hi.2; omega
      have hsum0 : ∑ i ∈ 𝒝.filter (· < r), (Y i).card = 0 := by
        rw [𝓳.mp hlt_empty]; simp
      have hY0 : (Y r).card ≤ 4 * m := by
        have h1 := hY_card r; rw [hr0] at h1
        simp only [zero_add, 𝖔] at h1
        omega
      have hdiv : (Y r).card / 600 ≤ (4 * m) / 600 := 𝖓 hY0
      have hIS0 : (IS ∩ Y r).card ≤ (4 * m) / 600 + 603 := by omega
      have h128 : 128 * (IS ∩ Y r).card ≤ 2 * m := by omega
      have hmul := hBadR_mul r
      rw [hr0] at hmul
      simp only [zero_add, 𝖔] at hmul
      have h2m_pos : 0 < 2 * m := by omega
      have hcomb : 128 * (BadR r).card * (2 * m) ≤ (2 * m).factorial * (2 * m) := by
        calc 128 * (BadR r).card * (2 * m)
            = 128 * ((BadR r).card * (2 * m)) := by ring
          _ ≤ 128 * ((IS ∩ Y r).card * (2 * m).factorial) := 𝒨 128 hmul
          _ = (128 * (IS ∩ Y r).card) * (2 * m).factorial := by ring
          _ ≤ (2 * m) * (2 * m).factorial := 𝒥 _ h128
          _ = (2 * m).factorial * (2 * m) := by ring
      exact 𝓒 hcomb h2m_pos
    have hBad_ge1 : ∀ r : Fin K, 1 ≤ r.val → 64 * K * (BadR r).card ≤ (2 * m).factorial := by
      intro r hr1
      let C := (2 * m).choose (r.val + 1)
      have hC_pos : 0 < C := Nat.choose_pos (by have := r.isLt; nlinarith)
      have hKm : K ≤ m := by nlinarith
      have hC_ge_m2 : m ^ 2 ≤ C := by
        have hmid : (2 * m).choose 2 ≤ C :=
          h_choose_mid (by omega) (by have := r.isLt; omega)
        have hc2 : (2 * m).choose 2 = m * (2 * m - 1) := by
          rw [Nat.choose_two_right]
          have : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
            rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
          exact this
        have hm2 : m ^ 2 ≤ m * (2 * m - 1) := by
          rw [sq]; exact 𝒨 m (by omega)
        omega
      have hsum_prev : ∑ i ∈ 𝒝.filter (· < r), (Y i).card ≤ 4 * (2 * m).choose r.val := by
        have h1 : ∑ i ∈ 𝒝.filter (· < r), (Y i).card ≤
            ∑ i ∈ 𝒝.filter (· < r), 2 * (2 * m).choose (i.val + 1) := 𝒺 fun i _ => hY_card i
        have h2 : ∑ i ∈ 𝒝.filter (· < r), (2 * m).choose (i.val + 1) =
            ∑ j ∈ 𝒱 r.val, (2 * m).choose (j + 1) := by
          refine 𝓏 (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi; exact 𝒣.mpr (𝒜.mp hi).2
          · intro a _ b _ e; exact Fin.ext e
          · intro j hj
            have hjlt : j < r.val := 𝒣.mp hj
            exact ⟨⟨j, lt_trans hjlt r.isLt⟩, 𝒜.mpr ⟨𝒞 _, hjlt⟩, rfl⟩
        have h3 := sum_choose_le_two_mul h3600 r.val (le_of_lt r.isLt)
        rw [← 𝔘, h2] at h1
        omega
      have hY_av := hY_avoid r (2000 * K) (by omega)
      have hdiv_le : (Y r).card / (2000 * K) ≤ (2 * C) / (2000 * K) := 𝖓 (hY_card r)
      have hIS_le : (IS ∩ Y r).card ≤ (2 * C) / (2000 * K) + (2000 * K + 3) + 16 * (2 * m).choose r.val := by
        omega
      have hpart1 : 10 * (64 * K * ((2 * C) / (2000 * K))) ≤ C := by
        have hmd := Ĉ (2 * C) (2000 * K)
        have h1 : 2000 * K * ((2 * C) / (2000 * K)) ≤ 2 * C := hmd
        have h2 : 10 * (64 * K * ((2 * C) / (2000 * K))) * 2 ≤ 2000 * K * ((2 * C) / (2000 * K)) := by
          have : 10 * (64 * K * ((2 * C) / (2000 * K))) * 2 = 1280 * (K * ((2 * C) / (2000 * K))) := by ring
          have : 2000 * K * ((2 * C) / (2000 * K)) = 2000 * (K * ((2 * C) / (2000 * K))) := by ring
          omega
        omega
      have hpart2 : 10 * (64 * K * (2000 * K + 3)) ≤ C := by
        have hK2 : 10 * (64 * K * (2000 * K + 3)) ≤ 1300000 * K ^ 2 := by nlinarith
        have h400m : 1300000 * K ^ 2 ≤ 400 * m := by nlinarith
        have hm_le_m2 : 400 * m ≤ m ^ 2 := by nlinarith
        omega
      have hpart3 : 10 * (64 * K * (16 * (2 * m).choose r.val)) ≤ 3 * C := by
        have hrel := 𝕌 (2 * m) r.val
        have hmc : m * (2 * m).choose r.val ≤ K * C := by
          have h1 : m ≤ 2 * m - r.val := by have := r.isLt; omega
          have h2 : r.val + 1 ≤ K := r.isLt
          have h3 : (2 * m).choose r.val * m ≤ (2 * m).choose r.val * (2 * m - r.val) := 𝒨 _ h1
          rw [← hrel] at h3
          have h4 : C * (r.val + 1) ≤ C * K := 𝒨 C h2
          dsimp only [C] at h4 ⊢
          linarith
        have hmul_m : (10 * (64 * K * (16 * (2 * m).choose r.val))) * m ≤ (3 * C) * m := by
          calc (10 * (64 * K * (16 * (2 * m).choose r.val))) * m
              = 10240 * K * (m * (2 * m).choose r.val) := by ring
            _ ≤ 10240 * K * (K * C) := 𝒨 _ hmc
            _ = (10240 * K ^ 2) * C := by ring
            _ ≤ (3 * m) * C := 𝒥 C (by nlinarith)
            _ = (3 * C) * m := by ring
        exact 𝓒 hmul_m (by omega)
      have h64K : 64 * K * (IS ∩ Y r).card ≤ C := by
        have h10 : 10 * (64 * K * (IS ∩ Y r).card) ≤ 10 * C := by
          have hexp : 10 * (64 * K * ((2 * C) / (2000 * K) + (2000 * K + 3) + 16 * (2 * m).choose r.val)) =
              10 * (64 * K * ((2 * C) / (2000 * K))) + 10 * (64 * K * (2000 * K + 3)) +
              10 * (64 * K * (16 * (2 * m).choose r.val)) := by ring
          have hle := 𝒨 (10 * (64 * K)) hIS_le
          have hassoc : 10 * (64 * K) * (IS ∩ Y r).card = 10 * (64 * K * (IS ∩ Y r).card) := by ring
          have hassoc2 : 10 * (64 * K) * ((2 * C) / (2000 * K) + (2000 * K + 3) + 16 * (2 * m).choose r.val) =
              10 * (64 * K * ((2 * C) / (2000 * K) + (2000 * K + 3) + 16 * (2 * m).choose r.val)) := by ring
          omega
        omega
      have hmul := hBadR_mul r
      have hcomb : 64 * K * (BadR r).card * C ≤ (2 * m).factorial * C := by
        calc 64 * K * (BadR r).card * C
            = 64 * K * ((BadR r).card * C) := by ring
          _ ≤ 64 * K * ((IS ∩ Y r).card * (2 * m).factorial) := 𝒨 _ hmul
          _ = (64 * K * (IS ∩ Y r).card) * (2 * m).factorial := by ring
          _ ≤ C * (2 * m).factorial := 𝒥 _ h64K
          _ = (2 * m).factorial * C := by ring
      exact 𝓒 hcomb hC_pos
    have hcov_all : (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
        ∃ r : Fin K, center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS) ⊆
        𝒝.biUnion BadR := by
      intro σ hσ
      obtain ⟨r, hr⟩ := (𝒜.mp hσ).2
      exact 𝓇.mpr ⟨r, 𝒞 r, 𝒜.mpr ⟨𝒞 _, hr⟩⟩
    have hsum_K : (∑ r : Fin K, (BadR r).card) * (128 * K) ≤ (3 * K) * (2 * m).factorial := by
      let r0 : Fin K := ⟨0, by omega⟩
      have hsp := 𝓓 (𝒝 : Finset (Fin K)) (fun r => (BadR r).card) (𝒞 r0)
      rw [← hsp, add_mul]
      have h0_term : (BadR r0).card * (128 * K) ≤ K * (2 * m).factorial := by
        have := hBad0 r0 rfl
        calc (BadR r0).card * (128 * K) = K * (128 * (BadR r0).card) := by ring
          _ ≤ K * (2 * m).factorial := 𝒨 K this
      have hrest_term : (∑ r ∈ 𝒝.erase r0, (BadR r).card) * (128 * K) ≤
          (2 * K) * (2 * m).factorial := by
        rw [𝓜]
        have hterm : ∀ r ∈ 𝒝.erase r0, (BadR r).card * (128 * K) ≤ 2 * (2 * m).factorial := by
          intro r hr
          have hne : r ≠ r0 := (𝒾.mp hr).1
          have hr1 : 1 ≤ r.val := by
            by_contra h0; push Not at h0
            exact hne (Fin.ext (by dsimp only [r0]; omega))
          have := hBad_ge1 r hr1
          calc (BadR r).card * (128 * K) = 2 * (64 * K * (BadR r).card) := by ring
            _ ≤ 2 * (2 * m).factorial := 𝒨 2 this
        calc ∑ r ∈ 𝒝.erase r0, (BadR r).card * (128 * K)
            ≤ ∑ _r ∈ 𝒝.erase r0, 2 * (2 * m).factorial := 𝒺 hterm
          _ = (𝒝.erase r0).card * (2 * (2 * m).factorial) := by rw [𝓅, smul_eq_mul]
          _ ≤ K * (2 * (2 * m).factorial) := by
              apply 𝒥
              calc (𝒝.erase r0).card ≤ (𝒝 : Finset (Fin K)).card := 𝒤 (𝔗 _ _)
                _ = K := by simp
          _ = (2 * K) * (2 * m).factorial := by ring
      linarith
    have hcard_le : (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
        ∃ r : Fin K, center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS).card ≤ ∑ r : Fin K, (BadR r).card :=
      le_trans (𝒤 hcov_all) 𝓦
    have hmul_tot : (32 * (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
        ∃ r : Fin K, center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS).card) * (4 * K) ≤
        (2 * m).factorial * (4 * K) := by
      calc (32 * (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              ∃ r : Fin K, center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS).card) * (4 * K)
          = (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              ∃ r : Fin K, center (f (∑ i ∈ idx r, (σ i).val)) ∈ IS).card * (128 * K) := by ring
        _ ≤ (∑ r : Fin K, (BadR r).card) * (128 * K) := 𝒥 _ hcard_le
        _ ≤ (3 * K) * (2 * m).factorial := hsum_K
        _ ≤ (4 * K) * (2 * m).factorial := 𝒥 _ (by omega)
        _ = (2 * m).factorial * (4 * K) := by ring
    exact 𝓒 hmul_tot (by omega)
  have hp := hside IS_p Yp fp hfp_inj hYp_card hYp_cov hYp_avoid
  have hn := hside IS_n Ym fn hfn_inj hYm_card hYm_cov hYm_avoid
  have hun : (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
      ∃ r : Fin K, center (fp (∑ i ∈ idx r, (σ i).val)) ∈ IS_p ∨
                   center (fn (∑ i ∈ idx r, (σ i).val)) ∈ IS_n).card ≤
      (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
        ∃ r : Fin K, center (fp (∑ i ∈ idx r, (σ i).val)) ∈ IS_p).card +
      (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
        ∃ r : Fin K, center (fn (∑ i ∈ idx r, (σ i).val)) ∈ IS_n).card := by
    calc _ ≤ ((𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              ∃ r : Fin K, center (fp (∑ i ∈ idx r, (σ i).val)) ∈ IS_p) ∪
             (𝒝.filter fun σ : Fin (2 * m) ≃ D =>
              ∃ r : Fin K, center (fn (∑ i ∈ idx r, (σ i).val)) ∈ IS_n)).card := by
            apply 𝒤; intro σ hσ
            rw [𝒸, 𝒜, 𝒜]
            rcases (𝒜.mp hσ).2 with ⟨r, h | h⟩
            · exact Or.inl ⟨𝒞 _, r, h⟩
            · exact Or.inr ⟨𝒞 _, r, h⟩
      _ ≤ _ := 𝓈 _ _
  omega

def blkIdx {s : ℕ} (ℓ : Fin (4 * s)) : Fin s :=
  if h : ℓ.val < 2 * s then ⟨ℓ.val / 2, by omega⟩
  else ⟨(ℓ.val - 2 * s) / 2, by omega⟩

def qtrIdx {s : ℕ} (ℓ : Fin (4 * s)) : Fin 4 :=
  if ℓ.val < 2 * s then ⟨ℓ.val % 2, by omega⟩
  else ⟨2 + (ℓ.val - 2 * s) % 2, by omega⟩

def posOf {s : ℕ} (j : Fin s) (q : Fin 4) : Fin (4 * s) :=
  if q.val < 2 then ⟨2 * j.val + q.val, by omega⟩
  else ⟨2 * s + 2 * j.val + (q.val - 2), by omega⟩

lemma blk_qtr_posOf {s : ℕ} (j : Fin s) (q : Fin 4) :
    blkIdx (posOf j q) = j ∧ qtrIdx (posOf j q) = q := by
  unfold blkIdx qtrIdx posOf
  split_ifs with h1 h2 h3
  · exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩

lemma posOf_blk_qtr {s : ℕ} (ℓ : Fin (4 * s)) :
    posOf (blkIdx ℓ) (qtrIdx ℓ) = ℓ := by
  unfold posOf blkIdx qtrIdx
  split_ifs with h1 h2 h3 <;> (dsimp only at * ; try omega) <;>
    (apply Fin.ext; dsimp only; omega)

lemma blkIdx_pair_eq {s : ℕ} (r : Fin (2 * s)) :
    blkIdx (⟨2 * r.val, by omega⟩ : Fin (4 * s)) = blkIdx (⟨2 * r.val + 1, by omega⟩ : Fin (4 * s)) := by
  unfold blkIdx
  by_cases hr : r.val < s
  · have h1 : 2 * r.val < 2 * s := by omega
    have h2 : 2 * r.val + 1 < 2 * s := by omega
    simp only [h1, h2, dite_true]
    apply Fin.ext; dsimp only; omega
  · have h1 : ¬ (2 * r.val < 2 * s) := by omega
    have h2 : ¬ (2 * r.val + 1 < 2 * s) := by omega
    simp only [h1, h2, dite_false]
    apply Fin.ext; dsimp only; omega

lemma exists_partial_block {s : ℕ} (hs : 1 ≤ s) {i j : ℕ}
    (hij : i ≤ j) (hj : j < 4 * s) (hprop : ¬(i = 0 ∧ j = 4 * s - 1)) :
    ∃ r : Fin s,
      (∃ q : Fin 4, i ≤ (posOf r q).val ∧ (posOf r q).val ≤ j) ∧
      (∃ q : Fin 4, ¬(i ≤ (posOf r q).val ∧ (posOf r q).val ≤ j)) := by
  by_cases hlt : j < 2 * s
  · let ℓ : Fin (4 * s) := ⟨i, by omega⟩
    let r := blkIdx ℓ
    let q := qtrIdx ℓ
    refine ⟨r, ⟨q, ?_⟩, ⟨⟨2, by omega⟩, ?_⟩⟩
    · have hp := posOf_blk_qtr ℓ
      have hv : (posOf r q).val = i := congrArg Fin.val hp
      omega
    · simp only [posOf]; split_ifs <;> (dsimp only at *; omega)
  · by_cases hge : 2 * s ≤ i
    · let ℓ : Fin (4 * s) := ⟨i, by omega⟩
      let r := blkIdx ℓ
      let q := qtrIdx ℓ
      refine ⟨r, ⟨q, ?_⟩, ⟨⟨0, by omega⟩, ?_⟩⟩
      · have hp := posOf_blk_qtr ℓ
        have hv : (posOf r q).val = i := congrArg Fin.val hp
        omega
      · simp only [posOf]; split_ifs <;> (dsimp only at *; omega)
    · by_cases hi0 : 0 < i
      · refine ⟨⟨0, by omega⟩, ⟨⟨2, by omega⟩, ?_⟩, ⟨⟨0, by omega⟩, ?_⟩⟩
        · simp only [posOf]; split_ifs <;> (dsimp only at *; omega)
        · simp only [posOf]; split_ifs <;> (dsimp only at *; omega)
      · have hjlt : j < 4 * s - 1 := by omega
        refine ⟨⟨s - 1, by omega⟩, ⟨⟨1, by omega⟩, ?_⟩, ⟨⟨3, by omega⟩, ?_⟩⟩
        · simp only [posOf]; split_ifs <;> (dsimp only at *; omega)
        · simp only [posOf]; split_ifs <;> (dsimp only at *; omega)

def qtrIndices (N : ℕ) (q : Fin 4) : Finset (Fin N) :=
  let d := N / 4
  match q.val with
  | 0 => 𝒝.filter fun i : Fin N => i.val < d
  | 1 => 𝒝.filter fun i : Fin N => d ≤ i.val ∧ i.val < 2 * d
  | 2 => 𝒝.filter fun i : Fin N => 2 * d ≤ i.val ∧ i.val < 3 * d
  | _ => 𝒝.filter fun i : Fin N => 3 * d ≤ i.val

lemma qtrIndices_disjoint {N : ℕ} {q₁ q₂ : Fin 4} (hne : q₁ ≠ q₂) :
    Disjoint (qtrIndices N q₁) (qtrIndices N q₂) := by
  rw [𝒢]
  intro i h1 h2
  rcases q₁ with ⟨v₁, hv₁⟩; rcases q₂ with ⟨v₂, hv₂⟩
  have hne' : v₁ ≠ v₂ := fun h => hne (Fin.ext h)
  interval_cases v₁ <;> interval_cases v₂ <;>
    (try exact hne' rfl) <;>
    (simp only [qtrIndices, 𝒜, 𝒞, true_and] at h1 h2; omega)

lemma qtrIndices_card_ge {N : ℕ} (q : Fin 4) : N / 4 ≤ (qtrIndices N q).card := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hNpos : 0 < N := 𝔚 hN0
  let d := N / 4
  have h4d : 4 * d ≤ N := Ĉ N 4
  rcases q with ⟨v, hv⟩
  interval_cases v
  · have hbij : (𝒱 d).card ≤ (qtrIndices N ⟨0, by omega⟩).card := by
      refine 𝒯 (fun t => if h : t < N then (⟨t, h⟩ : Fin N) else ⟨0, hNpos⟩) ?_ ?_
      · intro t ht
        rw [𝒳, 𝒣] at ht
        have hlt : t < N := by omega
        rw [𝒳]; simp [qtrIndices, d, hlt, ht]
      · intro a ha b hb e
        rw [𝒳, 𝒣] at ha hb
        have haN : a < N := by omega
        have hbN : b < N := by omega
        simp only [dif_pos haN, dif_pos hbN] at e
        exact congrArg Fin.val e
    simpa [d] using hbij
  · have hbij : (𝒱 d).card ≤ (qtrIndices N ⟨1, by omega⟩).card := by
      refine 𝒯 (fun t => if h : d + t < N then (⟨d + t, h⟩ : Fin N) else ⟨0, hNpos⟩) ?_ ?_
      · intro t ht
        rw [𝒳, 𝒣] at ht
        have hlt : d + t < N := by omega
        rw [𝒳]; simp only [qtrIndices, dif_pos hlt, 𝒜, 𝒞, true_and]
        dsimp only [d]; omega
      · intro a ha b hb e
        rw [𝒳, 𝒣] at ha hb
        have haN : d + a < N := by omega
        have hbN : d + b < N := by omega
        simp only [dif_pos haN, dif_pos hbN] at e
        have := congrArg Fin.val e; dsimp only at this; omega
    simpa [d] using hbij
  · have hbij : (𝒱 d).card ≤ (qtrIndices N ⟨2, by omega⟩).card := by
      refine 𝒯 (fun t => if h : 2 * d + t < N then (⟨2 * d + t, h⟩ : Fin N) else ⟨0, hNpos⟩) ?_ ?_
      · intro t ht
        rw [𝒳, 𝒣] at ht
        have hlt : 2 * d + t < N := by omega
        rw [𝒳]; simp only [qtrIndices, dif_pos hlt, 𝒜, 𝒞, true_and]
        dsimp only [d]; omega
      · intro a ha b hb e
        rw [𝒳, 𝒣] at ha hb
        have haN : 2 * d + a < N := by omega
        have hbN : 2 * d + b < N := by omega
        simp only [dif_pos haN, dif_pos hbN] at e
        have := congrArg Fin.val e; dsimp only at this; omega
    simpa [d] using hbij
  · have hbij : (𝒱 d).card ≤ (qtrIndices N ⟨3, by omega⟩).card := by
      refine 𝒯 (fun t => if h : 3 * d + t < N then (⟨3 * d + t, h⟩ : Fin N) else ⟨0, hNpos⟩) ?_ ?_
      · intro t ht
        rw [𝒳, 𝒣] at ht
        have hlt : 3 * d + t < N := by omega
        rw [𝒳]; simp only [qtrIndices, dif_pos hlt, 𝒜, 𝒞, true_and]
        dsimp only [d]; omega
      · intro a ha b hb e
        rw [𝒳, 𝒣] at ha hb
        have haN : 3 * d + a < N := by omega
        have hbN : 3 * d + b < N := by omega
        simp only [dif_pos haN, dif_pos hbN] at e
        have := congrArg Fin.val e; dsimp only at this; omega
    simpa [d] using hbij

lemma qtrIndices_card_le {N : ℕ} (q : Fin 4) : (qtrIndices N q).card ≤ N / 4 + 3 := by
  let d := N / 4
  have h4d : N ≤ 4 * d + 3 := by omega
  rcases q with ⟨v, hv⟩
  interval_cases v
  · have hbij : (qtrIndices N ⟨0, by omega⟩).card ≤ (𝒱 d).card := by
      refine 𝒯 (fun i : Fin N => i.val) ?_ ?_
      · intro i hi
        rw [𝒳] at hi ⊢
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at hi
        exact 𝒣.mpr hi
      · intro a _ b _ e; exact Fin.ext e
    rw [𝓠] at hbij; omega
  · have hbij : (qtrIndices N ⟨1, by omega⟩).card ≤ (𝒱 d).card := by
      refine 𝒯 (fun i : Fin N => i.val - d) ?_ ?_
      · intro i hi
        rw [𝒳] at hi ⊢
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at hi
        exact 𝒣.mpr (by dsimp only [d] at *; omega)
      · intro a ha b hb e
        rw [𝒳] at ha hb
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at ha hb
        dsimp only at e; exact Fin.ext (by dsimp only [d] at *; omega)
    rw [𝓠] at hbij; omega
  · have hbij : (qtrIndices N ⟨2, by omega⟩).card ≤ (𝒱 d).card := by
      refine 𝒯 (fun i : Fin N => i.val - 2 * d) ?_ ?_
      · intro i hi
        rw [𝒳] at hi ⊢
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at hi
        exact 𝒣.mpr (by dsimp only [d] at *; omega)
      · intro a ha b hb e
        rw [𝒳] at ha hb
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at ha hb
        dsimp only at e; exact Fin.ext (by dsimp only [d] at *; omega)
    rw [𝓠] at hbij; omega
  · have hbij : (qtrIndices N ⟨3, by omega⟩).card ≤ (𝒱 (d + 3)).card := by
      refine 𝒯 (fun i : Fin N => i.val - 3 * d) ?_ ?_
      · intro i hi
        rw [𝒳] at hi ⊢
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at hi
        exact 𝒣.mpr (by dsimp only [d] at *; omega)
      · intro a ha b hb e
        rw [𝒳] at ha hb
        simp only [qtrIndices, 𝒜, 𝒞, true_and] at ha hb
        dsimp only at e; exact Fin.ext (by dsimp only [d] at *; omega)
    rw [𝓠] at hbij; omega

lemma qtrIndices_biUnion_univ (N : ℕ) :
    (𝒝 : Finset (Fin 4)).biUnion (qtrIndices N) = 𝒝 := by
  ext i
  simp only [𝓇, 𝒞, true_and, iff_true]
  by_cases h0 : i.val < N / 4
  · exact ⟨⟨0, by omega⟩, by simp [qtrIndices, h0]⟩
  · by_cases h1 : i.val < 2 * (N / 4)
    · exact ⟨⟨1, by omega⟩, by simp [qtrIndices]; omega⟩
    · by_cases h2 : i.val < 3 * (N / 4)
      · exact ⟨⟨2, by omega⟩, by simp [qtrIndices]; omega⟩
      · exact ⟨⟨3, by omega⟩, by simp [qtrIndices]; omega⟩

lemma card_pi_filter_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (r : ι) (B : ℕ) (P : (∀ j, X j) → Prop) [DecidablePred P]
    (hcond : ∀ ω₀ : ∀ j, X j,
      (𝒝.filter fun x : X r => P (𝒧 ω₀ r x)).card * B ≤ 𝒡 (X r)) :
    (𝒝.filter P).card * B ≤ 𝒡 (∀ j, X j) := by
  classical
  let Rest := ∀ j : {j : ι // j ≠ r}, X j.val
  let split : (∀ j, X j) ≃ X r × Rest :=
    { toFun := fun ω => (ω r, fun j => ω j.val)
      invFun := fun ⟨x, rest⟩ j => if h : j = r then h ▸ x else rest ⟨j, h⟩
      left_inv := fun ω => by
        funext j; dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨x, rest⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj] }
  have hcard_Ω : 𝒡 (∀ j, X j) = 𝒡 (X r) * 𝒡 Rest := by
    rw [𝓛 split, 𝕡]
  have hcard_filt : (𝒝.filter P).card =
      ∑ rest : Rest, (𝒝.filter fun x : X r => P (split.symm (x, rest))).card := by
    have h1 : (𝒝.filter P).card =
        (𝒝.filter fun p : X r × Rest => P (split.symm p)).card := by
      refine 𝓨 (fun ω _ => split ω) ?_ ?_ ?_
      · intro ω hω; exact 𝒜.mpr ⟨𝒞 _, by simpa using (𝒜.mp hω).2⟩
      · intro a _ b _ e; exact split.injective e
      · intro p hp; exact ⟨split.symm p, 𝒜.mpr ⟨𝒞 _, (𝒜.mp hp).2⟩, by simp⟩
    rw [h1]
    simp only [𝔃]
    rw [𝕄]
  have hfiber_le : ∀ rest : Rest,
      (𝒝.filter fun x : X r => P (split.symm (x, rest))).card * B ≤ 𝒡 (X r) := by
    intro rest
    by_cases hne : Nonempty (X r)
    · obtain ⟨x₀⟩ := hne
      let ω₀ := split.symm (x₀, rest)
      have hupd : ∀ x : X r, split.symm (x, rest) = 𝒧 ω₀ r x := by
        intro x; funext j
        change (if h : j = r then h ▸ x else rest ⟨j, h⟩) = 𝒧 (fun j' => if h' : j' = r then h' ▸ x₀ else rest ⟨j', h'⟩) r x j
        dsimp only [𝒧]
        split_ifs with h
        · subst h; rfl
        · rfl
      simpa only [hupd] using hcond ω₀
    · have h0 : 𝒡 (X r) = 0 := ĕ.mpr (not_nonempty_iff.mp hne)
      have he : (𝒝.filter fun x : X r => P (split.symm (x, rest))) = ∅ := by
        ext x; exact (hne ⟨x⟩).elim
      rw [he, 𝕊, zero_mul]; omega
  rw [hcard_Ω, hcard_filt, 𝓜]
  calc ∑ rest : Rest, (𝒝.filter fun x : X r => P (split.symm (x, rest))).card * B
      ≤ ∑ _rest : Rest, 𝒡 (X r) := 𝒺 fun rest _ => hfiber_le rest
    _ = 𝒡 Rest * 𝒡 (X r) := by rw [𝓅, 𝓊, smul_eq_mul]
    _ = 𝒡 (X r) * 𝒡 Rest := mul_comm _ _



def castIdx {k s : ℕ} (D : Fin s → Finset (ZMod k)) {j₁ j₂ : Fin s} (h : j₁ = j₂) :
    Fin (D j₁).card ↪ Fin (D j₂).card :=
  (finCongr (congrArg (fun j => (D j).card) h)).toEmbedding

def qtrSum {k s : ℕ} (D : Fin s → Finset (ZMod k))
    (ω : ∀ j : Fin s, Fin (D j).card ≃ D j) (ℓ : Fin (4 * s)) : ZMod k :=
  ∑ i ∈ qtrIndices (D (blkIdx ℓ)).card (qtrIdx ℓ), (ω (blkIdx ℓ) i).val

def qtrSet {k s : ℕ} (D : Fin s → Finset (ZMod k))
    (ω : ∀ j : Fin s, Fin (D j).card ≃ D j) (ℓ : Fin (4 * s)) : Finset (ZMod k) :=
  (qtrIndices (D (blkIdx ℓ)).card (qtrIdx ℓ)).image fun i => (ω (blkIdx ℓ) i).val

lemma sum_qtrSet {k s : ℕ} (D : Fin s → Finset (ZMod k))
    (ω : ∀ j : Fin s, Fin (D j).card ≃ D j) (ℓ : Fin (4 * s)) :
    ∑ x ∈ qtrSet D ω ℓ, x = qtrSum D ω ℓ := 𝓑 fun _a _ _b _ e => (ω (blkIdx ℓ)).injective (Subtype.ext e)

lemma card_split_event_le {k m K s : ℕ} (hm : 99999 ≤ m) (hK : 50 ≤ K)
    (h3600 : 3600 * K ^ 2 ≤ m) (_hs : 1 ≤ s)
    (D : Fin s → Finset (ZMod k))
    (hD_bounds : ∀ j : Fin s, 2 * m ≤ (D j).card ∧ (D j).card ≤ 200 * m)
    (h_pow_choose : ∀ N r : ℕ, r ≤ N → N ^ r ≤ N.choose r * r ^ r)
    (h_choose_mid : ∀ {N K' k' : ℕ}, K' ≤ k' → k' ≤ N - K' → N.choose K' ≤ N.choose k')
    (h_anti : ∀ (j : Fin s) (I : Finset (Fin (D j).card)) (x : ZMod k),
      (𝒝.filter fun σ : Fin (D j).card ≃ D j => (∑ t ∈ I, (σ t).val) = x).card *
        (D j).card.choose I.card ≤ (D j).card.factorial)
    (h_qtr_disj : ∀ {N : ℕ} {q₁ q₂ : Fin 4}, q₁ ≠ q₂ → Disjoint (qtrIndices N q₁) (qtrIndices N q₂))
    (h_qtr_ge : ∀ {N : ℕ} (q : Fin 4), N / 4 ≤ (qtrIndices N q).card)
    (_h_qtr_un : ∀ N : ℕ, (𝒝 : Finset (Fin 4)).biUnion (qtrIndices N) = 𝒝)
    (h_partial : ∀ {i j : ℕ}, i ≤ j → j < 4 * s → ¬(i = 0 ∧ j = 4 * s - 1) →
      ∃ r : Fin s,
        (∃ q : Fin 4, i ≤ (posOf r q).val ∧ (posOf r q).val ≤ j) ∧
        (∃ q : Fin 4, ¬(i ≤ (posOf r q).val ∧ (posOf r q).val ≤ j)))
    (h_pi : ∀ (r : Fin s) (B : ℕ) (P : (∀ j : Fin s, Fin (D j).card ≃ D j) → Prop) [DecidablePred P],
      (∀ ω₀, (𝒝.filter fun x : Fin (D r).card ≃ D r => P (𝒧 ω₀ r x)).card * B ≤ 𝒡 (Fin (D r).card ≃ D r)) →
      (𝒝.filter P).card * B ≤ 𝒡 (∀ j : Fin s, Fin (D j).card ≃ D j))
    (c : ZMod k) {i j : ℕ} (hij : i ≤ j) (hj : j < 4 * s) (hprop : ¬(i = 0 ∧ j = 4 * s - 1))
    (ℓL ℓR : Fin (4 * s)) (sL sR : Bool)
    (hℓL : (sL = true → ℓL.val < i) ∧ (sL = false → ℓL.val = i))
    (hℓR : (sR = true → j < ℓR.val) ∧ (sR = false → ℓR.val = j))
    (JL : Finset (Fin (D (blkIdx ℓL)).card)) (JR : Finset (Fin (D (blkIdx ℓR)).card))
    (hJL_sub : JL ⊆ qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)) (hJL_card : JL.card ≤ K)
    (hJR_sub : JR ⊆ qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)) (hJR_card : JR.card ≤ K)
    (hLR_disj : ∀ hEq : blkIdx ℓL = blkIdx ℓR, i = j → sL = false → sR = false →
      Disjoint (JL.map (castIdx D hEq)) JR) :
    (𝒝.filter fun ω : ∀ j : Fin s, Fin (D j).card ≃ D j =>
      c + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j),
            qtrSum D ω ℓ) +
      (if sL then ∑ t ∈ JL, (ω (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω (blkIdx ℓL) t).val)) +
      (if sR then ∑ t ∈ JR, (ω (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω (blkIdx ℓR) t).val)) = 0).card *
      8 ^ (m / 4) ≤ 𝒡 (∀ j : Fin s, Fin (D j).card ≃ D j) := by
  classical
  obtain ⟨r, ⟨qIn, hqIn⟩, ⟨qOut, hqOut⟩⟩ := h_partial hij hj hprop
  let N := (D r).card
  have hN_ge : 2 * m ≤ N := (hD_bounds r).1
  have h8_le : 8 ^ (m / 4) ≤ N.choose (m / 4) := by
    have hm4_le : m / 4 ≤ N := by omega
    have hpc := h_pow_choose N (m / 4) hm4_le
    have h8_mul : 8 * (m / 4) ≤ N := by omega
    have hpow_le : 8 ^ (m / 4) * (m / 4) ^ (m / 4) ≤ N.choose (m / 4) * (m / 4) ^ (m / 4) := by
      rw [← mul_pow]
      exact le_trans (𝕠 h8_mul _) hpc
    have hpos : 0 < (m / 4) ^ (m / 4) := pow_pos (by omega) _
    exact 𝓒 hpow_le hpos
  let QInSet : Finset (Fin 4) := 𝒝.filter fun q : Fin 4 => i ≤ (posOf r q).val ∧ (posOf r q).val ≤ j
  let Base : Finset (Fin N) := QInSet.biUnion (qtrIndices N)
  have hBase_pw : 𝔾 (QInSet : Set (Fin 4)) (qtrIndices N) := fun a _ b _ hne => h_qtr_disj hne
  have hBase_ge : N / 4 ≤ Base.card := by
    have hmem : qIn ∈ QInSet := 𝒜.mpr ⟨𝒞 _, hqIn⟩
    exact le_trans (h_qtr_ge qIn) (𝒤 (Ĝ (qtrIndices N) hmem))
  have hBase_le : Base.card ≤ N - N / 4 := by
    have hdisj_out : Disjoint Base (qtrIndices N qOut) := by
      rw [ĭ]
      intro q hq
      have hne : q ≠ qOut := by
        intro heq; subst heq; exact hqOut (𝒜.mp hq).2
      exact h_qtr_disj hne
    have hun_le : Base.card + (qtrIndices N qOut).card ≤ N := by
      rw [← 𝓪 hdisj_out]
      calc (Base ∪ qtrIndices N qOut).card ≤ (𝒝 : Finset (Fin N)).card := 𝖍 _
        _ = N := by simp
    have hgo := h_qtr_ge (N := N) qOut
    omega
  let JL_r : Finset (Fin N) :=
    if h : blkIdx ℓL = r then JL.map (castIdx D h) else ∅
  let JR_r : Finset (Fin N) :=
    if h : blkIdx ℓR = r then JR.map (castIdx D h) else ∅
  have hJLr_card : JL_r.card ≤ K := by
    dsimp only [JL_r]; split_ifs
    · rw [Ā]; exact hJL_card
    · simp
  have hJRr_card : JR_r.card ≤ K := by
    dsimp only [JR_r]; split_ifs
    · rw [Ā]; exact hJR_card
    · simp
  have hJLr_sub_Base : sL = false → JL_r ⊆ Base := by
    intro hsL
    dsimp only [JL_r]; split_ifs with h
    · intro t ht
      rcases 𝔆.mp ht with ⟨u, hu, rfl⟩
      have huq : u ∈ qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL) := hJL_sub hu
      have hmemQ : qtrIdx ℓL ∈ QInSet := by
        rw [𝒜]; refine ⟨𝒞 _, ?_⟩
        have hp : posOf r (qtrIdx ℓL) = ℓL := by rw [← h]; exact posOf_blk_qtr ℓL
        rw [hp, hℓL.2 hsL]; omega
      refine 𝓇.mpr ⟨qtrIdx ℓL, hmemQ, ?_⟩
      subst h; simpa [castIdx] using huq
    · exact 𝔢 _
  have hJLr_disj_Base : sL = true → Disjoint JL_r Base := by
    intro hsL
    dsimp only [JL_r]; split_ifs with h
    · rw [𝕨]
      intro q hq
      have hne : qtrIdx ℓL ≠ q := by
        intro heq
        have hp : posOf r q = ℓL := by rw [← heq, ← h]; exact posOf_blk_qtr ℓL
        have h1 := (𝒜.mp hq).2
        have h2 := hℓL.1 hsL
        rw [hp] at h1; omega
      have hdisj := h_qtr_disj (N := N) hne
      refine 𝒹 ?_ hdisj
      intro t ht; rcases 𝔆.mp ht with ⟨u, hu, rfl⟩
      have huq := hJL_sub hu; subst h; simpa [castIdx] using huq
    · exact 𝔌 _
  have hJRr_sub_Base : sR = false → JR_r ⊆ Base := by
    intro hsR
    dsimp only [JR_r]; split_ifs with h
    · intro t ht
      rcases 𝔆.mp ht with ⟨u, hu, rfl⟩
      have huq := hJR_sub hu
      have hmemQ : qtrIdx ℓR ∈ QInSet := by
        rw [𝒜]; refine ⟨𝒞 _, ?_⟩
        have hp : posOf r (qtrIdx ℓR) = ℓR := by rw [← h]; exact posOf_blk_qtr ℓR
        rw [hp, hℓR.2 hsR]; omega
      refine 𝓇.mpr ⟨qtrIdx ℓR, hmemQ, ?_⟩
      subst h; simpa [castIdx] using huq
    · exact 𝔢 _
  have hJRr_disj_Base : sR = true → Disjoint JR_r Base := by
    intro hsR
    dsimp only [JR_r]; split_ifs with h
    · rw [𝕨]
      intro q hq
      have hne : qtrIdx ℓR ≠ q := by
        intro heq
        have hp : posOf r q = ℓR := by rw [← heq, ← h]; exact posOf_blk_qtr ℓR
        have h1 := (𝒜.mp hq).2
        have h2 := hℓR.1 hsR
        rw [hp] at h1; omega
      have hdisj := h_qtr_disj (N := N) hne
      refine 𝒹 ?_ hdisj
      intro t ht; rcases 𝔆.mp ht with ⟨u, hu, rfl⟩
      have huq := hJR_sub hu; subst h; simpa [castIdx] using huq
    · exact 𝔌 _
  have hJLr_disj_JRr : Disjoint JL_r JR_r := by
    dsimp only [JL_r, JR_r]
    split_ifs with h1 h2
    · by_cases hqeq : qtrIdx ℓL = qtrIdx ℓR
      · have hℓeq : ℓL = ℓR := by
          rw [← posOf_blk_qtr ℓL, ← posOf_blk_qtr ℓR, h1, h2, hqeq]
        cases hsL : sL <;> cases hsR : sR
        · have hij_eq : i = j := by
            have := hℓL.2 hsL; have := hℓR.2 hsR; rw [hℓeq] at *; omega
          have hd := hLR_disj (h1.trans h2.symm) hij_eq hsL hsR
          rw [𝒢] at hd ⊢
          intro t ht1 ht2
          rcases 𝔆.mp ht1 with ⟨u₁, hu₁, rfl⟩
          rcases 𝔆.mp ht2 with ⟨u₂, hu₂, heq⟩
          have hu_eq : castIdx D (h1.trans h2.symm) u₁ = u₂ := by
            apply Fin.ext
            have hval := congrArg Fin.val heq
            simpa [castIdx] using hval.symm
          exact hd (𝔆.mpr ⟨u₁, hu₁, hu_eq⟩) hu₂
        · have := hℓL.2 hsL; have := hℓR.1 hsR; rw [hℓeq] at *; omega
        · have := hℓL.1 hsL; have := hℓR.2 hsR; rw [hℓeq] at *; omega
        · have := hℓL.1 hsL; have := hℓR.1 hsR; rw [hℓeq] at *; omega
      · have hdisj := h_qtr_disj (N := N) hqeq
        refine 𝒹 ?_ (𝓋 ?_ hdisj)
        · intro t ht; rcases 𝔆.mp ht with ⟨u, hu, rfl⟩; have := hJL_sub hu; subst h1; simpa [castIdx] using this
        · intro t ht; rcases 𝔆.mp ht with ⟨u, hu, rfl⟩; have := hJR_sub hu; subst h2; simpa [castIdx] using this
    · exact 𝕰 _
    · exact 𝔌 _
    · exact 𝔌 _
  let I1 : Finset (Fin N) := if sL then Base ∪ JL_r else Base \ JL_r
  let I_r : Finset (Fin N) := if sR then I1 ∪ JR_r else I1 \ JR_r
  have hIr_bounds : m / 4 ≤ I_r.card ∧ I_r.card ≤ N - m / 4 := by
    have hK_small : 2 * K ≤ m / 4 := by
      have : 3600 * K ≤ m := by nlinarith
      omega
    have hI1_ge : Base.card - K ≤ I1.card := by
      dsimp only [I1]; split_ifs
      · exact le_trans (𝕷 _ _) (𝒤 𝒻)
      · have := 𝓾 Base JL_r
        have : (Base ∩ JL_r).card ≤ JL_r.card := 𝒤 𝔏
        omega
    have hI1_le : I1.card ≤ Base.card + K := by
      dsimp only [I1]; split_ifs
      · have := 𝓈 Base JL_r; omega
      · have := 𝒤 (𝔡 (s := Base) (t := JL_r)); omega
    have hIr_ge : I1.card - K ≤ I_r.card := by
      dsimp only [I_r]; split_ifs
      · exact le_trans (𝕷 _ _) (𝒤 𝒻)
      · have := 𝓾 I1 JR_r
        have : (I1 ∩ JR_r).card ≤ JR_r.card := 𝒤 𝔏
        omega
    have hIr_le : I_r.card ≤ I1.card + K := by
      dsimp only [I_r]; split_ifs
      · have := 𝓈 I1 JR_r; omega
      · have := 𝒤 (𝔡 (s := I1) (t := JR_r)); omega
    omega
  have h8_le_Ir : 8 ^ (m / 4) ≤ N.choose I_r.card :=
    le_trans h8_le (h_choose_mid hIr_bounds.1 hIr_bounds.2)
  apply h_pi r (8 ^ (m / 4))
  intro ω₀
  let otherIntervals : ZMod k :=
    ∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j ∧ blkIdx ℓ ≠ r),
      qtrSum D ω₀ ℓ
  let otherL : ZMod k :=
    if blkIdx ℓL = r then 0
    else if sL then ∑ t ∈ JL, (ω₀ (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω₀ (blkIdx ℓL) t).val)
  let otherR : ZMod k :=
    if blkIdx ℓR = r then 0
    else if sR then ∑ t ∈ JR, (ω₀ (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω₀ (blkIdx ℓR) t).val)
  let C_rest : ZMod k := c + otherIntervals + otherL + otherR
  have hsum_split : ∀ x : Fin N ≃ D r,
      let ω := 𝒧 ω₀ r x
      c + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j),
            qtrSum D ω ℓ) +
      (if sL then ∑ t ∈ JL, (ω (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω (blkIdx ℓL) t).val)) +
      (if sR then ∑ t ∈ JR, (ω (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω (blkIdx ℓR) t).val)) =
      (∑ t ∈ I_r, (x t).val) + C_rest := by
    intro x
    let ω := 𝒧 ω₀ r x
    have hsplit_int :
        ∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j), qtrSum D ω ℓ =
        (∑ t ∈ Base, (x t).val) + otherIntervals := by
      let S_all := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j
      let S_r := S_all.filter fun ℓ => blkIdx ℓ = r
      let S_nr := S_all.filter fun ℓ => blkIdx ℓ ≠ r
      have hpart : S_all = S_r ∪ S_nr := by
        ext ℓ; simp only [S_r, S_nr, 𝒸, 𝒜]
        constructor
        · intro h
          by_cases heq : blkIdx ℓ = r
          · exact Or.inl ⟨h, heq⟩
          · exact Or.inr ⟨h, heq⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint S_r S_nr := by
        rw [𝓘]; intro ℓ _ h1 h2; exact h2 h1
      change ∑ ℓ ∈ S_all, qtrSum D ω ℓ = _
      rw [hpart, 𝓖 hdisj]
      have hnr_eq : ∑ ℓ ∈ S_nr, qtrSum D ω ℓ = otherIntervals := by
        have hS_nr_eq : S_nr = (𝒝 : Finset (Fin (4 * s))).filter
            (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j ∧ blkIdx ℓ ≠ r) := by
          ext ℓ; simp only [S_nr, S_all, 𝒜, 𝒞, true_and, and_assoc]
        rw [hS_nr_eq]
        refine 𝒼 rfl fun ℓ hℓ => ?_
        have hne : blkIdx ℓ ≠ r := (𝒜.mp hℓ).2.2.2
        simp [qtrSum, ω, 𝓧 hne]
      have hr_eq : ∑ ℓ ∈ S_r, qtrSum D ω ℓ = ∑ t ∈ Base, (x t).val := by
        rw [𝕞 hBase_pw]
        refine 𝓏 (fun ℓ _ => qtrIdx ℓ) ?_ ?_ ?_ ?_
        · intro ℓ hℓ
          have h1 := (𝒜.mp hℓ).1
          have h2 : blkIdx ℓ = r := (𝒜.mp hℓ).2
          have h3 := (𝒜.mp h1).2
          rw [𝒜]; refine ⟨𝒞 _, ?_⟩
          have hp : posOf r (qtrIdx ℓ) = ℓ := by rw [← h2]; exact posOf_blk_qtr ℓ
          rw [hp]; exact h3
        · intro a ha b hb heq
          have ha2 : blkIdx a = r := (𝒜.mp ha).2
          have hb2 : blkIdx b = r := (𝒜.mp hb).2
          rw [← posOf_blk_qtr a, ← posOf_blk_qtr b, ha2, hb2, heq]
        · intro q hq
          have hq2 := (𝒜.mp hq).2
          refine ⟨posOf r q, ?_, (blk_qtr_posOf r q).2⟩
          rw [𝒜, 𝒜]
          exact ⟨⟨𝒞 _, hq2⟩, (blk_qtr_posOf r q).1⟩
        · intro ℓ hℓ
          have h2 : blkIdx ℓ = r := (𝒜.mp hℓ).2
          dsimp only [qtrSum, ω]
          subst h2
          simp [𝓌]
          rfl
      rw [hr_eq, hnr_eq]
    have hL_split : (if sL then ∑ t ∈ JL, (ω (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω (blkIdx ℓL) t).val)) =
        (if sL then ∑ t ∈ JL_r, (x t).val else -(∑ t ∈ JL_r, (x t).val)) + otherL := by
      dsimp only [JL_r, otherL, ω]
      by_cases h : blkIdx ℓL = r
      · simp only [dif_pos h, if_pos h, add_zero]
        subst h
        simp only [castIdx, 𝓌, Ă, Equiv.coe_toEmbedding, finCongr_refl, Equiv.refl_apply]
      · simp only [dif_neg h, if_neg h, 𝒴, neg_zero, ite_self, zero_add, 𝓧 h]
    have hR_split : (if sR then ∑ t ∈ JR, (ω (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω (blkIdx ℓR) t).val)) =
        (if sR then ∑ t ∈ JR_r, (x t).val else -(∑ t ∈ JR_r, (x t).val)) + otherR := by
      dsimp only [JR_r, otherR, ω]
      by_cases h : blkIdx ℓR = r
      · simp only [dif_pos h, if_pos h, add_zero]
        subst h
        simp only [castIdx, 𝓌, Ă, Equiv.coe_toEmbedding, finCongr_refl, Equiv.refl_apply]
      · simp only [dif_neg h, if_neg h, 𝒴, neg_zero, ite_self, zero_add, 𝓧 h]
    have hI1_sum : ∑ t ∈ I1, (x t).val =
        (∑ t ∈ Base, (x t).val) + (if sL then ∑ t ∈ JL_r, (x t).val else -(∑ t ∈ JL_r, (x t).val)) := by
      dsimp only [I1]
      cases hsL : sL
      · simp only [𝓢, ↓reduceIte]
        have hsub := hJLr_sub_Base hsL
        have hadd := 𝖜 hsub (f := fun t => (x t).val)
        rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq hadd
      · simp only [↓reduceIte]
        exact 𝓖 (hJLr_disj_Base hsL).symm
    have hIr_sum : ∑ t ∈ I_r, (x t).val =
        (∑ t ∈ I1, (x t).val) + (if sR then ∑ t ∈ JR_r, (x t).val else -(∑ t ∈ JR_r, (x t).val)) := by
      dsimp only [I_r]
      cases hsR : sR
      · simp only [𝓢, ↓reduceIte]
        have hsub : JR_r ⊆ I1 := by
          have hsubB := hJRr_sub_Base hsR
          dsimp only [I1]; split_ifs
          · exact Subset.trans hsubB 𝒻
          · intro t ht; exact 𝓂.mpr ⟨hsubB ht, 𝖆.mp hJLr_disj_JRr ht⟩
        have hadd := 𝖜 hsub (f := fun t => (x t).val)
        rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq hadd
      · simp only [↓reduceIte]
        have hdisjI1 : Disjoint I1 JR_r := by
          have hdB := (hJRr_disj_Base hsR).symm
          dsimp only [I1]; split_ifs
          · exact 𝕆.mpr ⟨hdB, hJLr_disj_JRr⟩
          · exact 𝒹 𝔡 hdB
        exact 𝓖 hdisjI1
    dsimp only
    rw [hsplit_int, hL_split, hR_split, hIr_sum, hI1_sum]
    dsimp only [C_rest]
    abel
  have hfilt_eq : (𝒝.filter fun x : Fin N ≃ D r =>
      let ω := 𝒧 ω₀ r x
      c + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j),
            qtrSum D ω ℓ) +
      (if sL then ∑ t ∈ JL, (ω (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω (blkIdx ℓL) t).val)) +
      (if sR then ∑ t ∈ JR, (ω (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω (blkIdx ℓR) t).val)) = 0) =
      (𝒝.filter fun x : Fin N ≃ D r => (∑ t ∈ I_r, (x t).val) = -C_rest) := by
    ext x; simp only [𝒜, 𝒞, true_and]
    rw [hsum_split x]
    exact eq_neg_iff_add_eq_zero.symm
  rw [hfilt_eq]
  have hcard_eq : 𝒡 (Fin N ≃ D r) = N.factorial := by
    let e : Fin N ≃ D r := 𝓡 (by simp [N])
    rw [𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm), 𝓫, 𝓉]
  rw [hcard_eq]
  calc (𝒝.filter fun x : Fin N ≃ D r => (∑ t ∈ I_r, (x t).val) = -C_rest).card * 8 ^ (m / 4)
      ≤ (𝒝.filter fun x : Fin N ≃ D r => (∑ t ∈ I_r, (x t).val) = -C_rest).card * N.choose I_r.card := 𝒨 _ h8_le_Ir
    _ ≤ N.factorial := h_anti r I_r (-C_rest)



def blkOff {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k)) (r : ℕ) : ℕ :=
  p_len + ∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => ℓ.val < r), (T ℓ).card

def blkSlice {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k))
    (a b : ℕ) (ℓ : Fin (4 * s)) : Finset (Fin (T ℓ).card) :=
  𝒝.filter fun i : Fin (T ℓ).card =>
    a ≤ blkOff p_len T ℓ.val + i.val ∧ blkOff p_len T ℓ.val + i.val < b

lemma card_pi_filter_mul_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (r : ι) (B : ℕ) (P : (∀ j, X j) → Prop) [DecidablePred P]
    (hcond : ∀ ω₀ : ∀ j, X j,
      (𝒝.filter fun x : X r => P (𝒧 ω₀ r x)).card * B ≤ 2 * 𝒡 (X r)) :
    (𝒝.filter P).card * B ≤ 2 * 𝒡 (∀ j, X j) := by
  classical
  let Rest := ∀ j : {j : ι // j ≠ r}, X j.val
  let split : (∀ j, X j) ≃ X r × Rest :=
    { toFun := fun ω => (ω r, fun j => ω j.val)
      invFun := fun ⟨x, rest⟩ j => if h : j = r then h ▸ x else rest ⟨j, h⟩
      left_inv := fun ω => by
        funext j; dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨x, rest⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj] }
  have hcard_Ω : 𝒡 (∀ j, X j) = 𝒡 (X r) * 𝒡 Rest := by
    rw [𝓛 split, 𝕡]
  have hcard_filt : (𝒝.filter P).card =
      ∑ rest : Rest, (𝒝.filter fun x : X r => P (split.symm (x, rest))).card := by
    have h1 : (𝒝.filter P).card =
        (𝒝.filter fun p : X r × Rest => P (split.symm p)).card := by
      refine 𝓨 (fun ω _ => split ω) ?_ ?_ ?_
      · intro ω hω; exact 𝒜.mpr ⟨𝒞 _, by simpa using (𝒜.mp hω).2⟩
      · intro a _ b _ e; exact split.injective e
      · intro p hp; exact ⟨split.symm p, 𝒜.mpr ⟨𝒞 _, (𝒜.mp hp).2⟩, by simp⟩
    rw [h1]
    simp only [𝔃]
    rw [𝕄]
  have hfiber_le : ∀ rest : Rest,
      (𝒝.filter fun x : X r => P (split.symm (x, rest))).card * B ≤ 2 * 𝒡 (X r) := by
    intro rest
    by_cases hne : Nonempty (X r)
    · obtain ⟨x₀⟩ := hne
      let ω₀ := split.symm (x₀, rest)
      have hupd : ∀ x : X r, split.symm (x, rest) = 𝒧 ω₀ r x := by
        intro x; funext j
        change (if h : j = r then h ▸ x else rest ⟨j, h⟩) = 𝒧 (fun j' => if h' : j' = r then h' ▸ x₀ else rest ⟨j', h'⟩) r x j
        dsimp only [𝒧]
        split_ifs with h
        · subst h; rfl
        · rfl
      simpa only [hupd] using hcond ω₀
    · have he : (𝒝.filter fun x : X r => P (split.symm (x, rest))) = ∅ := by
        ext x; exact (hne ⟨x⟩).elim
      rw [he, 𝕊, zero_mul]; omega
  rw [hcard_Ω, hcard_filt, 𝓜]
  calc ∑ rest : Rest, (𝒝.filter fun x : X r => P (split.symm (x, rest))).card * B
      ≤ ∑ _rest : Rest, (2 * 𝒡 (X r)) := 𝒺 fun rest _ => hfiber_le rest
    _ = 𝒡 Rest * (2 * 𝒡 (X r)) := by rw [𝓅, 𝓊, smul_eq_mul]
    _ = 2 * (𝒡 (X r) * 𝒡 Rest) := by ring

def extendPrefix {d N : ℕ} (hd : d ≤ N) (h : Equiv.Perm (Fin d)) : Equiv.Perm (Fin N) where
  toFun i := if hi : i.val < d then ⟨(h ⟨i.val, hi⟩).val, by omega⟩ else i
  invFun i := if hi : i.val < d then ⟨(h.symm ⟨i.val, hi⟩).val, by omega⟩ else i
  left_inv i := by
    dsimp only; split_ifs with h1 h2
    · apply Fin.ext; dsimp only; have := h.symm_apply_apply ⟨i.val, h1⟩; exact congrArg Fin.val this
    · exfalso; exact h2 (h ⟨i.val, h1⟩).isLt
    · rfl
  right_inv i := by
    dsimp only; split_ifs with h1 h2
    · apply Fin.ext; dsimp only; have := h.apply_symm_apply ⟨i.val, h1⟩; exact congrArg Fin.val this
    · exfalso; exact h2 (h.symm ⟨i.val, h1⟩).isLt
    · rfl

def extendSuffix {s0 N : ℕ} (hs0 : s0 ≤ N) (h : Equiv.Perm (Fin (N - s0))) : Equiv.Perm (Fin N) where
  toFun i := if hi : s0 ≤ i.val then ⟨s0 + (h ⟨i.val - s0, by omega⟩).val, by omega⟩ else i
  invFun i := if hi : s0 ≤ i.val then ⟨s0 + (h.symm ⟨i.val - s0, by omega⟩).val, by omega⟩ else i
  left_inv i := by
    dsimp only; split_ifs with h1 h2
    · apply Fin.ext; dsimp only
      have heq : (⟨s0 + (h ⟨i.val - s0, by omega⟩).val - s0, by omega⟩ : Fin (N - s0)) =
          h ⟨i.val - s0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, h.symm_apply_apply]; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl
  right_inv i := by
    dsimp only; split_ifs with h1 h2
    · apply Fin.ext; dsimp only
      have heq : (⟨s0 + (h.symm ⟨i.val - s0, by omega⟩).val - s0, by omega⟩ : Fin (N - s0)) =
          h.symm ⟨i.val - s0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, h.apply_symm_apply]; dsimp only; omega
    · exfalso; apply h2; dsimp only; omega
    · rfl

lemma step1_exists_good_split {k m K s A_card : ℕ}
    (hm : 99999 ≤ m) (hK : 50 ≤ K) (h3600 : 3600 * K ^ 2 ≤ m)
    (hs : 3 ≤ s) (h4s_le : 4 * s ≤ A_card + 1)
    (htype1 : 400 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) ≤ 8 ^ (m / 4))
    (D : Fin s → Finset (ZMod k))
    (hD_bounds : ∀ j : Fin s, 2 * m ≤ (D j).card ∧ (D j).card ≤ 200 * m)
    (hD_first : (D ⟨0, by omega⟩).card = 2 * m)
    (hD_last : (D ⟨s - 1, by omega⟩).card = 2 * m)
    (center : ZMod k → ℤ) (δ : ZMod k)
    (IS_p IS_n : Finset ℤ)
    (hISp_le : IS_p.card ≤ A_card + 1) (hISn_le : IS_n.card ≤ A_card + 1)
    (h_qtr_le : ∀ {N : ℕ} (q : Fin 4), (qtrIndices N q).card ≤ N / 4 + 3)
    (h_pow_le_K : ∀ {α : Type} [DecidableEq α] (Q : Finset α),
      (Q.powerset.filter fun J => J.card ≤ K).card ≤ (Q.card + 1) ^ K)
    (h_markov : ∀ {Ω H : Type} [Fintype Ω] [Fintype H]
      (act : H → Ω ≃ Ω) (bad : Ω → Prop) [DecidablePred bad],
      16 * (𝒝.filter bad).card ≤ 𝒡 Ω →
      4 * (𝒝.filter fun ω : Ω =>
        4 * (𝒝.filter fun h : H => ¬ bad (act h ω)).card < 3 * 𝒡 H).card ≤ 𝒡 Ω)
    (h_pi : ∀ (r : Fin s) (B : ℕ) (P : (∀ j : Fin s, Fin (D j).card ≃ D j) → Prop) [DecidablePred P],
      (∀ ω₀, (𝒝.filter fun x : Fin (D r).card ≃ D r => P (𝒧 ω₀ r x)).card * B ≤ 𝒡 (Fin (D r).card ≃ D r)) →
      (𝒝.filter P).card * B ≤ 𝒡 (∀ j : Fin s, Fin (D j).card ≃ D j))
    (h_split_ev : ∀ (c : ZMod k) {i j : ℕ}, i ≤ j → j < 4 * s → ¬(i = 0 ∧ j = 4 * s - 1) →
      ∀ (ℓL ℓR : Fin (4 * s)) (sL sR : Bool),
      ((sL = true → ℓL.val < i) ∧ (sL = false → ℓL.val = i)) →
      ((sR = true → j < ℓR.val) ∧ (sR = false → ℓR.val = j)) →
      ∀ (JL : Finset (Fin (D (blkIdx ℓL)).card)) (JR : Finset (Fin (D (blkIdx ℓR)).card)),
      JL ⊆ qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL) → JL.card ≤ K →
      JR ⊆ qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR) → JR.card ≤ K →
      (∀ hEq : blkIdx ℓL = blkIdx ℓR, i = j → sL = false → sR = false →
        Disjoint (JL.map (castIdx D hEq)) JR) →
      (𝒝.filter fun ω : ∀ j : Fin s, Fin (D j).card ≃ D j =>
        c + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j),
              qtrSum D ω ℓ) +
        (if sL then ∑ t ∈ JL, (ω (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω (blkIdx ℓL) t).val)) +
        (if sR then ∑ t ∈ JR, (ω (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω (blkIdx ℓR) t).val)) = 0).card *
        8 ^ (m / 4) ≤ 𝒡 (∀ j : Fin s, Fin (D j).card ≃ D j))
    (hbad_first : 16 * (𝒝.filter fun σ : Fin (D ⟨0, by omega⟩).card ≃ D ⟨0, by omega⟩ =>
      ∃ r : Fin K,
        center (-(∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨0, by omega⟩).card => t.val < r.val + 1), (σ t).val)) ∈ IS_p ∨
        center ((∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨0, by omega⟩).card => t.val < r.val + 1), (σ t).val) - δ) ∈ IS_n).card ≤
      (D ⟨0, by omega⟩).card.factorial)
    (hbad_last : 16 * (𝒝.filter fun σ : Fin (D ⟨s - 1, by omega⟩).card ≃ D ⟨s - 1, by omega⟩ =>
      ∃ r : Fin K,
        center ((∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨s - 1, by omega⟩).card => (D ⟨s - 1, by omega⟩).card - (r.val + 1) ≤ t.val), (σ t).val) - δ) ∈ IS_p ∨
        center (-(∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨s - 1, by omega⟩).card => (D ⟨s - 1, by omega⟩).card - (r.val + 1) ≤ t.val), (σ t).val)) ∈ IS_n).card ≤
      (D ⟨s - 1, by omega⟩).card.factorial) :
    ∃ ω : ∀ j : Fin s, Fin (D j).card ≃ D j,
      let T : Fin (4 * s) → Finset (ZMod k) := qtrSet D ω
      let τ : Fin (4 * s) → ZMod k := qtrSum D ω
      let j0 : Fin (4 * s) := ⟨0, by omega⟩
      let jl : Fin (4 * s) := ⟨4 * s - 1, by omega⟩
      (3 * (T j0).card.factorial ≤ 4 * (𝒝.filter fun t₀ : Fin (T j0).card ≃ T j0 =>
        ∀ r : Fin K,
          center (-(∑ i ∈ 𝒝.filter (fun i : Fin (T j0).card => i.val < r.val + 1), (t₀ i).val)) ∉ IS_p ∧
          center ((∑ i ∈ 𝒝.filter (fun i : Fin (T j0).card => i.val < r.val + 1), (t₀ i).val) - δ) ∉ IS_n).card) ∧
      (3 * (T jl).card.factorial ≤ 4 * (𝒝.filter fun tl : Fin (T jl).card ≃ T jl =>
        ∀ r : Fin K,
          center ((∑ i ∈ 𝒝.filter (fun i : Fin (T jl).card => (T jl).card - (r.val + 1) ≤ i.val), (tl i).val) - δ) ∉ IS_p ∧
          center (-(∑ i ∈ 𝒝.filter (fun i : Fin (T jl).card => (T jl).card - (r.val + 1) ≤ i.val), (tl i).val)) ∉ IS_n).card) ∧
      (∀ (i j : ℕ) (hij : i ≤ j) (hj : j < 4 * s) (_hprop : ¬(i = 0 ∧ j = 4 * s - 1))
        (sL sR : Bool) (SL SR : Finset (ZMod k)),
        SL.card ≤ K → SR.card ≤ K →
        (sL = true → ∃ h : 0 < i, SL ⊆ T ⟨i - 1, by omega⟩) →
        (sL = false → SL ⊆ T ⟨i, by omega⟩) →
        (sR = true → ∃ h : j + 1 < 4 * s, SR ⊆ T ⟨j + 1, by omega⟩) →
        (sR = false → SR ⊆ T ⟨j, by omega⟩) →
        (i = j → sL = false → sR = false → Disjoint SL SR) →
        (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j), τ ℓ) +
        (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) +
        (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) ≠ 0) ∧
      (∀ z ∈ IS_p, ∀ (j : ℕ) (hj : j + 1 < 4 * s) (sR : Bool) (SR : Finset (ZMod k)),
        SR.card ≤ K →
        (if sR then SR ⊆ T ⟨j + 1, by omega⟩ else SR ⊆ T ⟨j, by omega⟩) →
        (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => ℓ.val ≤ j), τ ℓ) +
        (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) ≠ 0) ∧
      (∀ z ∈ IS_n, ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < 4 * s) (sL : Bool) (SL : Finset (ZMod k)),
        SL.card ≤ K →
        (if sL then SL ⊆ T ⟨i - 1, by omega⟩ else SL ⊆ T ⟨i, by omega⟩) →
        (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val), τ ℓ) +
        (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) ≠ 0) := by
  classical
  let Ω := ∀ j : Fin s, Fin (D j).card ≃ D j
  have hΩ_pos : 0 < 𝒡 Ω := by
    have hne : Nonempty Ω := ⟨fun j => 𝓡 (by simp)⟩
    exact 𝖃.mpr hne
  let r0 : Fin s := ⟨0, by omega⟩
  let rl : Fin s := ⟨s - 1, by omega⟩
  let d0 : ℕ := (D r0).card / 4
  let dl_start : ℕ := 3 * ((D rl).card / 4)
  let dl : ℕ := (D rl).card - dl_start
  have hd0_le : d0 ≤ (D r0).card := Nat.div_le_self _ _
  have hdl_start_le : dl_start ≤ (D rl).card := by dsimp only [dl_start]; omega
  let act0 : Equiv.Perm (Fin d0) → Ω ≃ Ω := fun h =>
    { toFun := fun ω => 𝒧 ω r0 ((extendPrefix hd0_le h).trans (ω r0))
      invFun := fun ω => 𝒧 ω r0 ((extendPrefix hd0_le h.symm).trans (ω r0))
      left_inv := fun ω => by
        funext j; by_cases hj : j = r0
        · subst hj; simp only [𝓌]; ext i
          change (ω r0 (extendPrefix hd0_le h (extendPrefix hd0_le h.symm i))).val = (ω r0 i).val
          have heq : extendPrefix hd0_le h (extendPrefix hd0_le h.symm i) = i := by
            simp only [extendPrefix, Equiv.coe_fn_mk]; split_ifs with h1 h2
            · apply Fin.ext; dsimp only; have := h.apply_symm_apply ⟨i.val, h1⟩; exact congrArg Fin.val this
            · exfalso; exact h2 (h.symm ⟨i.val, h1⟩).isLt
            · rfl
          rw [heq]
        · simp [𝓧 hj]
      right_inv := fun ω => by
        funext j; by_cases hj : j = r0
        · subst hj; simp only [𝓌]; ext i
          change (ω r0 (extendPrefix hd0_le h.symm (extendPrefix hd0_le h i))).val = (ω r0 i).val
          have heq : extendPrefix hd0_le h.symm (extendPrefix hd0_le h i) = i := by
            simp only [extendPrefix, Equiv.coe_fn_mk]; split_ifs with h1 h2
            · apply Fin.ext; dsimp only; have := h.symm_apply_apply ⟨i.val, h1⟩; exact congrArg Fin.val this
            · exfalso; exact h2 (h ⟨i.val, h1⟩).isLt
            · rfl
          rw [heq]
        · simp [𝓧 hj] }
  let badFirstΩ : Ω → Prop := fun ω =>
    ∃ r : Fin K,
      center (-(∑ t ∈ 𝒝.filter (fun t : Fin (D r0).card => t.val < r.val + 1), (ω r0 t).val)) ∈ IS_p ∨
      center ((∑ t ∈ 𝒝.filter (fun t : Fin (D r0).card => t.val < r.val + 1), (ω r0 t).val) - δ) ∈ IS_n
  have hbadFirstΩ : 16 * (𝒝.filter badFirstΩ).card ≤ 𝒡 Ω := by
    rw [mul_comm]
    apply h_pi r0 16 badFirstΩ
    intro ω₀
    have hcard_r0 : 𝒡 (Fin (D r0).card ≃ D r0) = (D r0).card.factorial := by
      let e : Fin (D r0).card ≃ D r0 := 𝓡 (by simp)
      rw [𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm), 𝓫, 𝓉]
    rw [hcard_r0, mul_comm]
    simpa [badFirstΩ, 𝓌] using hbad_first
  have hBadAcc0_le := h_markov act0 badFirstΩ hbadFirstΩ
  let actL : Equiv.Perm (Fin dl) → Ω ≃ Ω := fun h =>
    { toFun := fun ω => 𝒧 ω rl ((extendSuffix hdl_start_le h).trans (ω rl))
      invFun := fun ω => 𝒧 ω rl ((extendSuffix hdl_start_le h.symm).trans (ω rl))
      left_inv := fun ω => by
        funext j; by_cases hj : j = rl
        · subst hj; simp only [𝓌]; ext i
          change (ω rl (extendSuffix hdl_start_le h (extendSuffix hdl_start_le h.symm i))).val = (ω rl i).val
          have heq : extendSuffix hdl_start_le h (extendSuffix hdl_start_le h.symm i) = i := by
            simp only [extendSuffix, Equiv.coe_fn_mk]; split_ifs with h1 h2
            · apply Fin.ext; dsimp only
              have hsub : (⟨dl_start + (h.symm ⟨i.val - dl_start, by omega⟩).val - dl_start, by omega⟩ : Fin dl) =
                  h.symm ⟨i.val - dl_start, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hsub, h.apply_symm_apply]; dsimp only; omega
            · exfalso; apply h2; dsimp only; omega
            · rfl
          rw [heq]
        · simp [𝓧 hj]
      right_inv := fun ω => by
        funext j; by_cases hj : j = rl
        · subst hj; simp only [𝓌]; ext i
          change (ω rl (extendSuffix hdl_start_le h.symm (extendSuffix hdl_start_le h i))).val = (ω rl i).val
          have heq : extendSuffix hdl_start_le h.symm (extendSuffix hdl_start_le h i) = i := by
            simp only [extendSuffix, Equiv.coe_fn_mk]; split_ifs with h1 h2
            · apply Fin.ext; dsimp only
              have hsub : (⟨dl_start + (h ⟨i.val - dl_start, by omega⟩).val - dl_start, by omega⟩ : Fin dl) =
                  h ⟨i.val - dl_start, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hsub, h.symm_apply_apply]; dsimp only; omega
            · exfalso; apply h2; dsimp only; omega
            · rfl
          rw [heq]
        · simp [𝓧 hj] }
  let badLastΩ : Ω → Prop := fun ω =>
    ∃ r : Fin K,
      center ((∑ t ∈ 𝒝.filter (fun t : Fin (D rl).card => (D rl).card - (r.val + 1) ≤ t.val), (ω rl t).val) - δ) ∈ IS_p ∨
      center (-(∑ t ∈ 𝒝.filter (fun t : Fin (D rl).card => (D rl).card - (r.val + 1) ≤ t.val), (ω rl t).val)) ∈ IS_n
  have hbadLastΩ : 16 * (𝒝.filter badLastΩ).card ≤ 𝒡 Ω := by
    rw [mul_comm]
    apply h_pi rl 16 badLastΩ
    intro ω₀
    have hcard_rl : 𝒡 (Fin (D rl).card ≃ D rl) = (D rl).card.factorial := by
      let e : Fin (D rl).card ≃ D rl := 𝓡 (by simp)
      rw [𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm), 𝓫, 𝓉]
    rw [hcard_rl, mul_comm]
    simpa [badLastΩ, 𝓌] using hbad_last
  have hBadAccL_le := h_markov actL badLastΩ hbadLastΩ
  have hQcard_le : ∀ ℓ : Fin (4 * s), ((qtrIndices (D (blkIdx ℓ)).card (qtrIdx ℓ)).powerset.filter fun J => J.card ≤ K).card ≤
      (52 * m) ^ K := by
    intro ℓ
    have h1 := h_pow_le_K (qtrIndices (D (blkIdx ℓ)).card (qtrIdx ℓ))
    have h2 := h_qtr_le (N := (D (blkIdx ℓ)).card) (qtrIdx ℓ)
    have h3 := (hD_bounds (blkIdx ℓ)).2
    have h4 : (qtrIndices (D (blkIdx ℓ)).card (qtrIdx ℓ)).card + 1 ≤ 52 * m := by omega
    exact le_trans h1 (𝕠 h4 K)
  let EvI_tuples :=
    ((𝒝 : Finset (Fin (4 * s))) ×ˢ (𝒝 : Finset (Fin (4 * s))) ×ˢ
     (𝒝 : Finset Bool) ×ˢ (𝒝 : Finset Bool)).filter fun x =>
      x.1.val ≤ x.2.1.val ∧ ¬(x.1.val = 0 ∧ x.2.1.val = 4 * s - 1) ∧
      (x.2.2.1 = true → 0 < x.1.val) ∧ (x.2.2.2 = true → x.2.1.val + 1 < 4 * s)
  let BadI_tup (x : Fin (4 * s) × Fin (4 * s) × Bool × Bool) : Finset Ω :=
    if hx : x ∈ EvI_tuples then
      have hspec := (𝒜.mp hx).2
      let i := x.1.val; let j := x.2.1.val; let sL := x.2.2.1; let sR := x.2.2.2
      let ℓL : Fin (4 * s) := if h : sL = true then ⟨i - 1, by have := hspec.2.2.1 h; omega⟩ else x.1
      let ℓR : Fin (4 * s) := if h : sR = true then ⟨j + 1, by have := hspec.2.2.2 h; omega⟩ else x.2.1
      let QL := (qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)).powerset.filter fun J => J.card ≤ K
      let QR := (qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)).powerset.filter fun J => J.card ≤ K
      let ValidPairs := (QL ×ˢ QR).filter fun (p : Finset (Fin (D (blkIdx ℓL)).card) × Finset (Fin (D (blkIdx ℓR)).card)) =>
        ∀ hEq : blkIdx ℓL = blkIdx ℓR, i = j → sL = false → sR = false →
          Disjoint (p.1.map (castIdx D hEq)) p.2
      ValidPairs.biUnion fun p =>
        𝒝.filter fun ω : Ω =>
          0 + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j),
                qtrSum D ω ℓ) +
          (if sL then ∑ t ∈ p.1, (ω (blkIdx ℓL) t).val else -(∑ t ∈ p.1, (ω (blkIdx ℓL) t).val)) +
          (if sR then ∑ t ∈ p.2, (ω (blkIdx ℓR) t).val else -(∑ t ∈ p.2, (ω (blkIdx ℓR) t).val)) = 0
    else ∅
  have hBadI_tup_le : ∀ x ∈ EvI_tuples, (BadI_tup x).card * 8 ^ (m / 4) ≤ (52 * m) ^ (2 * K) * 𝒡 Ω := by
    intro x hx
    dsimp only [BadI_tup]
    rw [dif_pos hx]
    have hspec := (𝒜.mp hx).2
    let i := x.1.val; let j := x.2.1.val; let sL := x.2.2.1; let sR := x.2.2.2
    let ℓL : Fin (4 * s) := if h : sL = true then ⟨i - 1, by have := hspec.2.2.1 h; omega⟩ else x.1
    let ℓR : Fin (4 * s) := if h : sR = true then ⟨j + 1, by have := hspec.2.2.2 h; omega⟩ else x.2.1
    let QL := (qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)).powerset.filter fun J => J.card ≤ K
    let QR := (qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)).powerset.filter fun J => J.card ≤ K
    let ValidPairs := (QL ×ˢ QR).filter fun (p : Finset (Fin (D (blkIdx ℓL)).card) × Finset (Fin (D (blkIdx ℓR)).card)) =>
      ∀ hEq : blkIdx ℓL = blkIdx ℓR, i = j → sL = false → sR = false →
        Disjoint (p.1.map (castIdx D hEq)) p.2
    have hVP_card : ValidPairs.card ≤ (52 * m) ^ (2 * K) := by
      calc ValidPairs.card ≤ (QL ×ˢ QR).card := 𝔛 _ _
        _ = QL.card * QR.card := 𝔣 _ _
        _ ≤ (52 * m) ^ K * (52 * m) ^ K := 𝔱 (hQcard_le ℓL) (hQcard_le ℓR)
        _ = (52 * m) ^ (2 * K) := by rw [← pow_add, two_mul]
    have hℓL_ok : (sL = true → ℓL.val < i) ∧ (sL = false → ℓL.val = i) := by
      constructor
      · intro h; dsimp only [ℓL]; rw [dif_pos h]; have := hspec.2.2.1 h; dsimp only [i]; omega
      · intro h; dsimp only [ℓL]; rw [dif_neg (by simp [h])]
    have hℓR_ok : (sR = true → j < ℓR.val) ∧ (sR = false → ℓR.val = j) := by
      constructor
      · intro h; dsimp only [ℓR]; rw [dif_pos h]; dsimp only [j]; omega
      · intro h; dsimp only [ℓR]; rw [dif_neg (by simp [h])]
    calc (ValidPairs.biUnion _).card * 8 ^ (m / 4)
        ≤ (∑ p ∈ ValidPairs, (𝒝.filter fun ω : Ω =>
            0 + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j),
                  qtrSum D ω ℓ) +
            (if sL then ∑ t ∈ p.1, (ω (blkIdx ℓL) t).val else -(∑ t ∈ p.1, (ω (blkIdx ℓL) t).val)) +
            (if sR then ∑ t ∈ p.2, (ω (blkIdx ℓR) t).val else -(∑ t ∈ p.2, (ω (blkIdx ℓR) t).val)) = 0).card) *
          8 ^ (m / 4) := 𝒥 _ 𝓦
      _ = ∑ p ∈ ValidPairs, _ * 8 ^ (m / 4) := 𝓜 _ _ _
      _ ≤ ∑ _p ∈ ValidPairs, 𝒡 Ω := by
          refine 𝒺 fun p hp => ?_
          have hp_mem := 𝓐.mp (𝒜.mp hp).1
          have hp_disj := (𝒜.mp hp).2
          exact h_split_ev 0 hspec.1 x.2.1.isLt hspec.2.1 ℓL ℓR sL sR hℓL_ok hℓR_ok p.1 p.2
            (𝓆.mp (𝒜.mp hp_mem.1).1) (𝒜.mp hp_mem.1).2
            (𝓆.mp (𝒜.mp hp_mem.2).1) (𝒜.mp hp_mem.2).2
            hp_disj
      _ = ValidPairs.card * 𝒡 Ω := by rw [𝓅, smul_eq_mul]
      _ ≤ (52 * m) ^ (2 * K) * 𝒡 Ω := 𝒥 _ hVP_card
  let BadI : Finset Ω := EvI_tuples.biUnion BadI_tup
  have hBadI_le : BadI.card * 8 ^ (m / 4) ≤ 4 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := by
    have hE_card : EvI_tuples.card ≤ 4 * (A_card + 1) ^ 2 := by
      have h1 : EvI_tuples.card ≤ (4 * s) * (4 * s) * 2 * 2 := by
        have hle := 𝔛 (s := (𝒝 : Finset (Fin (4 * s))) ×ˢ
          (𝒝 : Finset (Fin (4 * s))) ×ˢ (𝒝 : Finset Bool) ×ˢ (𝒝 : Finset Bool))
          (p := fun x => x.1.val ≤ x.2.1.val ∧ ¬(x.1.val = 0 ∧ x.2.1.val = 4 * s - 1) ∧
            (x.2.2.1 = true → 0 < x.1.val) ∧ (x.2.2.2 = true → x.2.1.val + 1 < 4 * s))
        simp only [𝔣, 𝓊, 𝓉, 𝕢] at hle
        calc EvI_tuples.card ≤ 4 * s * (4 * s * (2 * 2)) := hle
          _ = (4 * s) * (4 * s) * 2 * 2 := by ring
      have hsq : (4 * s) * (4 * s) ≤ (A_card + 1) ^ 2 := by rw [sq]; exact 𝔱 h4s_le h4s_le
      calc EvI_tuples.card ≤ (4 * s) * (4 * s) * 2 * 2 := h1
        _ = 4 * ((4 * s) * (4 * s)) := by ring
        _ ≤ 4 * (A_card + 1) ^ 2 := 𝒨 4 hsq
    calc BadI.card * 8 ^ (m / 4)
        ≤ (∑ x ∈ EvI_tuples, (BadI_tup x).card) * 8 ^ (m / 4) := 𝒥 _ 𝓦
      _ = ∑ x ∈ EvI_tuples, (BadI_tup x).card * 8 ^ (m / 4) := 𝓜 _ _ _
      _ ≤ ∑ _x ∈ EvI_tuples, (52 * m) ^ (2 * K) * 𝒡 Ω := 𝒺 hBadI_tup_le
      _ = EvI_tuples.card * ((52 * m) ^ (2 * K) * 𝒡 Ω) := by rw [𝓅, smul_eq_mul]
      _ ≤ (4 * (A_card + 1) ^ 2) * ((52 * m) ^ (2 * K) * 𝒡 Ω) := 𝒥 _ hE_card
      _ = 4 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := by ring
  let EvIIL_tuples :=
    (IS_p ×ˢ ((𝒝 : Finset (Fin (4 * s))).filter fun j => j.val + 1 < 4 * s) ×ˢ (𝒝 : Finset Bool))
  let BadIIL_tup (x : ℤ × Fin (4 * s) × Bool) : Finset Ω :=
    if hx : x.2.1.val + 1 < 4 * s then
      let z := x.1; let j := x.2.1; let sR := x.2.2
      let ℓR : Fin (4 * s) := if sR then ⟨j.val + 1, hx⟩ else j
      let QR := (qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)).powerset.filter fun J => J.card ≤ K
      QR.biUnion fun JR =>
        𝒝.filter fun ω : Ω =>
          (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => 0 ≤ ℓ.val ∧ ℓ.val ≤ j.val),
            qtrSum D ω ℓ) +
          (if false then ∑ t ∈ (∅ : Finset (Fin (D (blkIdx ⟨0, by omega⟩)).card)), (ω (blkIdx ⟨0, by omega⟩) t).val
           else -(∑ t ∈ (∅ : Finset (Fin (D (blkIdx ⟨0, by omega⟩)).card)), (ω (blkIdx ⟨0, by omega⟩) t).val)) +
          (if sR then ∑ t ∈ JR, (ω (blkIdx ℓR) t).val else -(∑ t ∈ JR, (ω (blkIdx ℓR) t).val)) = 0
    else ∅
  let BadIIL : Finset Ω := EvIIL_tuples.biUnion BadIIL_tup
  have hBadIIL_le : BadIIL.card * 8 ^ (m / 4) ≤ 2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := by
    have h52_le : (52 * m) ^ K ≤ (52 * m) ^ (2 * K) := 𝔿 (by omega) (by omega)
    have hE_card : EvIIL_tuples.card ≤ 2 * (A_card + 1) ^ 2 := by
      have h1 : EvIIL_tuples.card ≤ IS_p.card * ((4 * s) * 2) := by
        simp only [EvIIL_tuples, 𝔣, 𝓊, 𝕢]
        have hf : ((𝒝 : Finset (Fin (4 * s))).filter fun j => j.val + 1 < 4 * s).card ≤ 4 * s := by
          calc _ ≤ (𝒝 : Finset (Fin (4 * s))).card := 𝔛 _ _
            _ = 4 * s := by simp
        exact 𝒨 _ (𝒥 2 hf)
      have hmul : IS_p.card * (4 * s) ≤ (A_card + 1) ^ 2 := by rw [sq]; exact 𝔱 hISp_le h4s_le
      calc EvIIL_tuples.card ≤ IS_p.card * ((4 * s) * 2) := h1
        _ = 2 * (IS_p.card * (4 * s)) := by ring
        _ ≤ 2 * (A_card + 1) ^ 2 := 𝒨 2 hmul
    have htup : ∀ x ∈ EvIIL_tuples, (BadIIL_tup x).card * 8 ^ (m / 4) ≤ (52 * m) ^ (2 * K) * 𝒡 Ω := by
      intro x hx
      have hxj : x.2.1.val + 1 < 4 * s := (𝒜.mp (𝓐.mp (𝓐.mp hx).2).1).2
      dsimp only [BadIIL_tup]; rw [dif_pos hxj]
      let z := x.1; let j := x.2.1; let sR := x.2.2
      let ℓR : Fin (4 * s) := if sR then ⟨j.val + 1, hxj⟩ else j
      let QR := (qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)).powerset.filter fun J => J.card ≤ K
      have hℓR_ok : (sR = true → j.val < ℓR.val) ∧ (sR = false → ℓR.val = j.val) := by
        constructor <;> intro h <;> (dsimp only [ℓR]; simp [h])
      calc (QR.biUnion _).card * 8 ^ (m / 4)
          ≤ (∑ JR ∈ QR, _ ) * 8 ^ (m / 4) := 𝒥 _ 𝓦
        _ = ∑ JR ∈ QR, _ * 8 ^ (m / 4) := 𝓜 _ _ _
        _ ≤ ∑ _JR ∈ QR, 𝒡 Ω := by
            refine 𝒺 fun JR hJR => ?_
            exact h_split_ev (z : ZMod k) (𝔇 _) j.isLt (by omega) ⟨0, by omega⟩ ℓR false sR
              ⟨(fun h => by cases h), (fun _ => rfl)⟩ hℓR_ok ∅ JR
              (𝔢 _) (by simp)
              (𝓆.mp (𝒜.mp hJR).1) (𝒜.mp hJR).2
              (fun _ _ _ _ => 𝔌 _)
        _ = QR.card * 𝒡 Ω := by rw [𝓅, smul_eq_mul]
        _ ≤ (52 * m) ^ (2 * K) * 𝒡 Ω := 𝒥 _ (le_trans (hQcard_le ℓR) h52_le)
    calc BadIIL.card * 8 ^ (m / 4)
        ≤ (∑ x ∈ EvIIL_tuples, (BadIIL_tup x).card) * 8 ^ (m / 4) := 𝒥 _ 𝓦
      _ = ∑ x ∈ EvIIL_tuples, (BadIIL_tup x).card * 8 ^ (m / 4) := 𝓜 _ _ _
      _ ≤ ∑ _x ∈ EvIIL_tuples, (52 * m) ^ (2 * K) * 𝒡 Ω := 𝒺 htup
      _ = EvIIL_tuples.card * ((52 * m) ^ (2 * K) * 𝒡 Ω) := by rw [𝓅, smul_eq_mul]
      _ ≤ (2 * (A_card + 1) ^ 2) * ((52 * m) ^ (2 * K) * 𝒡 Ω) := 𝒥 _ hE_card
      _ = 2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := by ring
  let EvIIR_tuples :=
    (IS_n ×ˢ ((𝒝 : Finset (Fin (4 * s))).filter fun i => 0 < i.val) ×ˢ (𝒝 : Finset Bool))
  let BadIIR_tup (x : ℤ × Fin (4 * s) × Bool) : Finset Ω :=
    if hx : 0 < x.2.1.val then
      let z := x.1; let i := x.2.1; let sL := x.2.2
      let ℓL : Fin (4 * s) := if sL then ⟨i.val - 1, by omega⟩ else i
      let QL := (qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)).powerset.filter fun J => J.card ≤ K
      QL.biUnion fun JL =>
        𝒝.filter fun ω : Ω =>
          (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i.val ≤ ℓ.val ∧ ℓ.val ≤ 4 * s - 1),
            qtrSum D ω ℓ) +
          (if sL then ∑ t ∈ JL, (ω (blkIdx ℓL) t).val else -(∑ t ∈ JL, (ω (blkIdx ℓL) t).val)) +
          (if false then ∑ t ∈ (∅ : Finset (Fin (D (blkIdx ⟨4 * s - 1, by omega⟩)).card)), (ω (blkIdx ⟨4 * s - 1, by omega⟩) t).val
           else -(∑ t ∈ (∅ : Finset (Fin (D (blkIdx ⟨4 * s - 1, by omega⟩)).card)), (ω (blkIdx ⟨4 * s - 1, by omega⟩) t).val)) = 0
    else ∅
  let BadIIR : Finset Ω := EvIIR_tuples.biUnion BadIIR_tup
  have hBadIIR_le : BadIIR.card * 8 ^ (m / 4) ≤ 2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := by
    have h52_le : (52 * m) ^ K ≤ (52 * m) ^ (2 * K) := 𝔿 (by omega) (by omega)
    have hE_card : EvIIR_tuples.card ≤ 2 * (A_card + 1) ^ 2 := by
      have h1 : EvIIR_tuples.card ≤ IS_n.card * ((4 * s) * 2) := by
        simp only [EvIIR_tuples, 𝔣, 𝓊, 𝕢]
        have hf : ((𝒝 : Finset (Fin (4 * s))).filter fun i => 0 < i.val).card ≤ 4 * s := by
          calc _ ≤ (𝒝 : Finset (Fin (4 * s))).card := 𝔛 _ _
            _ = 4 * s := by simp
        exact 𝒨 _ (𝒥 2 hf)
      have hmul : IS_n.card * (4 * s) ≤ (A_card + 1) ^ 2 := by rw [sq]; exact 𝔱 hISn_le h4s_le
      calc EvIIR_tuples.card ≤ IS_n.card * ((4 * s) * 2) := h1
        _ = 2 * (IS_n.card * (4 * s)) := by ring
        _ ≤ 2 * (A_card + 1) ^ 2 := 𝒨 2 hmul
    have htup : ∀ x ∈ EvIIR_tuples, (BadIIR_tup x).card * 8 ^ (m / 4) ≤ (52 * m) ^ (2 * K) * 𝒡 Ω := by
      intro x hx
      have hxi : 0 < x.2.1.val := (𝒜.mp (𝓐.mp (𝓐.mp hx).2).1).2
      dsimp only [BadIIR_tup]; rw [dif_pos hxi]
      let z := x.1; let i := x.2.1; let sL := x.2.2
      let ℓL : Fin (4 * s) := if sL then ⟨i.val - 1, by omega⟩ else i
      let QL := (qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)).powerset.filter fun J => J.card ≤ K
      have hℓL_ok : (sL = true → ℓL.val < i.val) ∧ (sL = false → ℓL.val = i.val) := by
        constructor
        · intro h; dsimp only [ℓL]; simp [h]; omega
        · intro h; dsimp only [ℓL]; simp [h]
      calc (QL.biUnion _).card * 8 ^ (m / 4)
          ≤ (∑ JL ∈ QL, _ ) * 8 ^ (m / 4) := 𝒥 _ 𝓦
        _ = ∑ JL ∈ QL, _ * 8 ^ (m / 4) := 𝓜 _ _ _
        _ ≤ ∑ _JL ∈ QL, 𝒡 Ω := by
            refine 𝒺 fun JL hJL => ?_
            exact h_split_ev (z : ZMod k) (i := i.val) (j := 4 * s - 1)
              (by have := i.isLt; dsimp only [i]; omega) (by omega) (by dsimp only [i]; omega)
              ℓL ⟨4 * s - 1, by omega⟩ sL false
              hℓL_ok ⟨(fun h => by cases h), (fun _ => rfl)⟩ JL ∅
              (𝓆.mp (𝒜.mp hJL).1) (𝒜.mp hJL).2
              (𝔢 _) (by simp)
              (fun _ _ _ _ => 𝕰 _)
        _ = QL.card * 𝒡 Ω := by rw [𝓅, smul_eq_mul]
        _ ≤ (52 * m) ^ (2 * K) * 𝒡 Ω := 𝒥 _ (le_trans (hQcard_le ℓL) h52_le)
    calc BadIIR.card * 8 ^ (m / 4)
        ≤ (∑ x ∈ EvIIR_tuples, (BadIIR_tup x).card) * 8 ^ (m / 4) := 𝒥 _ 𝓦
      _ = ∑ x ∈ EvIIR_tuples, (BadIIR_tup x).card * 8 ^ (m / 4) := 𝓜 _ _ _
      _ ≤ ∑ _x ∈ EvIIR_tuples, (52 * m) ^ (2 * K) * 𝒡 Ω := 𝒺 htup
      _ = EvIIR_tuples.card * ((52 * m) ^ (2 * K) * 𝒡 Ω) := by rw [𝓅, smul_eq_mul]
      _ ≤ (2 * (A_card + 1) ^ 2) * ((52 * m) ^ (2 * K) * 𝒡 Ω) := 𝒥 _ hE_card
      _ = 2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := by ring
  let BadTypeI := BadI ∪ BadIIL ∪ BadIIR
  have hBadTypeI_le : 4 * BadTypeI.card ≤ 𝒡 Ω := by
    have hun : BadTypeI.card ≤ BadI.card + BadIIL.card + BadIIR.card :=
      le_trans (𝓈 _ _) (𝖕 (𝓈 _ _) _)
    have hmul : (4 * BadTypeI.card) * 8 ^ (m / 4) ≤ 𝒡 Ω * 8 ^ (m / 4) := by
      have h1 : (4 * BadTypeI.card) * 8 ^ (m / 4) ≤
          4 * (BadI.card * 8 ^ (m / 4) + BadIIL.card * 8 ^ (m / 4) + BadIIR.card * 8 ^ (m / 4)) := by
        have hm1 := 𝒥 (8 ^ (m / 4)) hun
        have hm2 := 𝒨 4 hm1
        calc (4 * BadTypeI.card) * 8 ^ (m / 4) = 4 * (BadTypeI.card * 8 ^ (m / 4)) := by ring
          _ ≤ 4 * ((BadI.card + BadIIL.card + BadIIR.card) * 8 ^ (m / 4)) := hm2
          _ = 4 * (BadI.card * 8 ^ (m / 4) + BadIIL.card * 8 ^ (m / 4) + BadIIR.card * 8 ^ (m / 4)) := by ring
      have h2 : BadI.card * 8 ^ (m / 4) + BadIIL.card * 8 ^ (m / 4) + BadIIR.card * 8 ^ (m / 4) ≤
          4 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω +
          2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω +
          2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω := 𝕚 (𝕚 hBadI_le hBadIIL_le) hBadIIR_le
      calc (4 * BadTypeI.card) * 8 ^ (m / 4)
          ≤ 4 * (BadI.card * 8 ^ (m / 4) + BadIIL.card * 8 ^ (m / 4) + BadIIR.card * 8 ^ (m / 4)) := h1
        _ ≤ 4 * (4 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω +
                 2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω +
                 2 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K) * 𝒡 Ω) := 𝒨 4 h2
        _ = (32 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K)) * 𝒡 Ω := by ring
        _ ≤ (400 * (A_card + 1) ^ 2 * (52 * m) ^ (2 * K)) * 𝒡 Ω := 𝒥 _ (𝒥 _ (𝒥 _ (by norm_num)))
        _ ≤ 8 ^ (m / 4) * 𝒡 Ω := 𝒥 _ htype1
        _ = 𝒡 Ω * 8 ^ (m / 4) := mul_comm _ _
    exact 𝓒 hmul (pow_pos (by norm_num) _)
  let BadAcc0 := 𝒝.filter fun ω : Ω =>
    4 * (𝒝.filter fun h : Equiv.Perm (Fin d0) => ¬ badFirstΩ (act0 h ω)).card <
      3 * 𝒡 (Equiv.Perm (Fin d0))
  let BadAccL := 𝒝.filter fun ω : Ω =>
    4 * (𝒝.filter fun h : Equiv.Perm (Fin dl) => ¬ badLastΩ (actL h ω)).card <
      3 * 𝒡 (Equiv.Perm (Fin dl))
  have hlt_univ : (BadAcc0 ∪ BadAccL ∪ BadTypeI).card < (𝒝 : Finset Ω).card := by
    have hun : (BadAcc0 ∪ BadAccL ∪ BadTypeI).card ≤ BadAcc0.card + BadAccL.card + BadTypeI.card :=
      le_trans (𝓈 _ _) (𝖕 (𝓈 _ _) _)
    have hA0 : 4 * BadAcc0.card ≤ 𝒡 Ω := hBadAcc0_le
    have hAL : 4 * BadAccL.card ≤ 𝒡 Ω := hBadAccL_le
    rw [𝓊]
    omega
  have hne_good : ((𝒝 : Finset Ω) \ (BadAcc0 ∪ BadAccL ∪ BadTypeI)).Nonempty := by
    rw [← 𝓗, 𝓬, 𝓥.mpr (𝓭 _)]
    omega
  obtain ⟨ω, hω⟩ := hne_good
  rw [𝓂, 𝒸, 𝒸] at hω
  have hnotAcc0 : ω ∉ BadAcc0 := fun h => hω.2 (Or.inl (Or.inl h))
  have hnotAccL : ω ∉ BadAccL := fun h => hω.2 (Or.inl (Or.inr h))
  have hnotI : ω ∉ BadI := fun h => hω.2 (Or.inr (𝒩 _ (𝒩 _ h)))
  have hnotIIL : ω ∉ BadIIL := fun h => hω.2 (Or.inr (𝒩 _ (𝒶 _ h)))
  have hnotIIR : ω ∉ BadIIR := fun h => hω.2 (Or.inr (𝒶 _ h))
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hge : 3 * 𝒡 (Equiv.Perm (Fin d0)) ≤
        4 * (𝒝.filter fun h : Equiv.Perm (Fin d0) => ¬ badFirstΩ (act0 h ω)).card := by
      by_contra hlt; push Not at hlt
      exact hnotAcc0 (𝒜.mpr ⟨𝒞 _, hlt⟩)
    let j0 : Fin (4 * s) := ⟨0, by omega⟩
    have hblk0 : blkIdx j0 = r0 := by simp [blkIdx, j0, r0, show 0 < 2 * s by omega]
    have hqtr0 : qtrIdx j0 = ⟨0, by omega⟩ := by simp [qtrIdx, j0, show 0 < 2 * s by omega]
    have hT0_card : (qtrSet D ω j0).card = d0 := by
      dsimp only [qtrSet]
      rw [𝓁 (fun a _ b _ e => (ω (blkIdx j0)).injective (Subtype.ext e)), hblk0, hqtr0]
      have hbij : (qtrIndices (D r0).card ⟨0, by omega⟩).card = (𝒱 d0).card := by
        refine 𝓨 (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [qtrIndices, 𝒜, 𝒞, true_and] at hi; exact 𝒣.mpr hi
        · intro a _ b _ e; exact Fin.ext e
        · intro t ht; have hlt := 𝒣.mp ht
          exact ⟨⟨t, lt_of_lt_of_le hlt hd0_le⟩, by simp [qtrIndices, d0, hlt], rfl⟩
      rw [hbij, 𝓠]
    let e0 : Fin d0 ≃ qtrSet D ω j0 :=
      Equiv.ofBijective (fun i : Fin d0 => ⟨(ω r0 ⟨i.val, lt_of_lt_of_le i.isLt hd0_le⟩).val, by
        dsimp only [qtrSet]; rw [hblk0, hqtr0]
        exact 𝒠.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hd0_le⟩, by simp [qtrIndices, d0, i.isLt], rfl⟩⟩)
        ((𝓃 _).mpr ⟨fun a b hab => by
          have hv : (ω r0 ⟨a.val, lt_of_lt_of_le a.isLt hd0_le⟩).val = (ω r0 ⟨b.val, lt_of_lt_of_le b.isLt hd0_le⟩).val :=
            congrArg (fun x : qtrSet D ω j0 => x.val) hab
          have hfin := congrArg (fun x : Fin (D r0).card => x.val) ((ω r0).injective (Subtype.ext hv))
          exact Fin.ext hfin,
          by simp [hT0_card]⟩)
    have hK_le_d0 : K ≤ d0 := by
      have hKsq : K ≤ K ^ 2 := by rw [sq]; exact 𝕵 K
      dsimp only [d0]; rw [hD_first]; omega
    have hcard_good : (𝒝.filter fun h : Equiv.Perm (Fin d0) => ¬ badFirstΩ (act0 h ω)).card ≤
        (𝒝.filter fun t₀ : Fin (qtrSet D ω j0).card ≃ qtrSet D ω j0 =>
          ∀ r : Fin K,
            center (-(∑ i ∈ 𝒝.filter (fun i : Fin (qtrSet D ω j0).card => i.val < r.val + 1), (t₀ i).val)) ∉ IS_p ∧
            center ((∑ i ∈ 𝒝.filter (fun i : Fin (qtrSet D ω j0).card => i.val < r.val + 1), (t₀ i).val) - δ) ∉ IS_n).card := by
      let cast0 : Fin (qtrSet D ω j0).card ≃ Fin d0 := finCongr hT0_card
      refine 𝒯 (fun h : Equiv.Perm (Fin d0) => (cast0.trans h).trans e0) ?_ ?_
      · intro h hh
        rw [𝒳, 𝒜] at hh ⊢
        refine ⟨𝒞 _, fun r => ?_⟩
        have hnot := hh.2
        have hsum_eq : ∑ i ∈ 𝒝.filter (fun i : Fin (qtrSet D ω j0).card => i.val < r.val + 1),
            (((cast0.trans h).trans e0) i).val =
            ∑ t ∈ 𝒝.filter (fun t : Fin (D r0).card => t.val < r.val + 1), ((act0 h ω) r0 t).val := by
          refine 𝓏 (fun i hi => ⟨i.val, by have := (𝒜.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi; simp only [𝒜, 𝒞, true_and]; exact (𝒜.mp hi).2
          · intro a _ b _ e; exact Fin.ext (congrArg (fun x : Fin (D r0).card => x.val) e)
          · intro t ht
            have hlt : t.val < r.val + 1 := (𝒜.mp ht).2
            exact ⟨⟨t.val, by omega⟩, by simp only [𝒜, 𝒞, true_and]; exact hlt, Fin.ext rfl⟩
          · intro i hi
            have hlt : i.val < r.val + 1 := (𝒜.mp hi).2
            have hid0 : i.val < d0 := by omega
            dsimp only [act0, Equiv.coe_fn_mk]; rw [𝓌]
            change (e0 (h (cast0 i))).val = (ω r0 (extendPrefix hd0_le h ⟨i.val, _⟩)).val
            have hc : cast0 i = ⟨i.val, hid0⟩ := Fin.ext rfl
            rw [hc]
            simp [e0, extendPrefix, hid0]
        rw [hsum_eq]
        constructor
        · intro hm; exact hnot ⟨r, Or.inl hm⟩
        · intro hm; exact hnot ⟨r, Or.inr hm⟩
      · intro h₁ _ h₂ _ heq
        ext i
        have h1 := congrArg (fun f => e0.symm (f (cast0.symm i))) heq
        simpa using congrArg Fin.val h1
    rw [𝓫, 𝓉] at hge
    have hge' : 3 * (qtrSet D ω j0).card.factorial ≤
        4 * (𝒝.filter fun h : Equiv.Perm (Fin d0) => ¬ badFirstΩ (act0 h ω)).card := by
      rw [hT0_card]; exact hge
    exact le_trans hge' (𝒨 4 hcard_good)
  ·
    have hge : 3 * 𝒡 (Equiv.Perm (Fin dl)) ≤
        4 * (𝒝.filter fun h : Equiv.Perm (Fin dl) => ¬ badLastΩ (actL h ω)).card := by
      by_contra hlt; push Not at hlt
      exact hnotAccL (𝒜.mpr ⟨𝒞 _, hlt⟩)
    let jl : Fin (4 * s) := ⟨4 * s - 1, by omega⟩
    have hblkl : blkIdx jl = rl := by
      unfold blkIdx; have hnot : ¬ (4 * s - 1 < 2 * s) := by omega
      simp only [jl, hnot, dite_false]; apply Fin.ext; dsimp only [rl]; omega
    have hqtrl : qtrIdx jl = ⟨3, by omega⟩ := by
      unfold qtrIdx; have hnot : ¬ (4 * s - 1 < 2 * s) := by omega
      simp only [jl, hnot, ite_false]; apply Fin.ext; dsimp only; omega
    have hTl_card : (qtrSet D ω jl).card = dl := by
      dsimp only [qtrSet]
      rw [𝓁 (fun a _ b _ e => (ω (blkIdx jl)).injective (Subtype.ext e)), hblkl, hqtrl]
      have hbij : (qtrIndices (D rl).card ⟨3, by omega⟩).card = (𝒱 dl).card := by
        refine 𝓨 (fun i _ => i.val - dl_start) ?_ ?_ ?_
        · intro i hi
          simp only [qtrIndices, 𝒜, 𝒞, true_and] at hi
          exact 𝒣.mpr (by dsimp only [dl, dl_start] at *; omega)
        · intro a ha b hb e
          simp only [qtrIndices, 𝒜, 𝒞, true_and] at ha hb
          exact Fin.ext (by dsimp only [dl_start] at *; omega)
        · intro t ht; have hlt := 𝒣.mp ht
          refine ⟨⟨dl_start + t, by dsimp only [dl] at hlt; omega⟩, ?_, by dsimp only; omega⟩
          simp only [qtrIndices, 𝒜, 𝒞, true_and]; dsimp only [dl_start]; omega
      rw [hbij, 𝓠]
    let eL : Fin dl ≃ qtrSet D ω jl :=
      Equiv.ofBijective (fun i : Fin dl => ⟨(ω rl ⟨dl_start + i.val, by dsimp only [dl] at i; omega⟩).val, by
        dsimp only [qtrSet]; rw [hblkl, hqtrl]
        exact 𝒠.mpr ⟨⟨dl_start + i.val, by dsimp only [dl] at i; omega⟩,
          by simp only [qtrIndices, 𝒜, 𝒞, true_and]; dsimp only [dl_start]; omega, rfl⟩⟩)
        ((𝓃 _).mpr ⟨fun a b hab => by
          have hv : (ω rl ⟨dl_start + a.val, by dsimp only [dl] at a; omega⟩).val =
              (ω rl ⟨dl_start + b.val, by dsimp only [dl] at b; omega⟩).val :=
            congrArg (fun x : qtrSet D ω jl => x.val) hab
          have := congrArg Fin.val ((ω rl).injective (Subtype.ext hv)); dsimp only at this; exact Fin.ext (by omega),
          by simp [hTl_card]⟩)
    have hK_le_dl : K ≤ dl := by
      have hKsq : K ≤ K ^ 2 := by rw [sq]; exact 𝕵 K
      dsimp only [dl, dl_start]; rw [hD_last]; omega
    have hcard_good : (𝒝.filter fun h : Equiv.Perm (Fin dl) => ¬ badLastΩ (actL h ω)).card ≤
        (𝒝.filter fun tl : Fin (qtrSet D ω jl).card ≃ qtrSet D ω jl =>
          ∀ r : Fin K,
            center ((∑ i ∈ 𝒝.filter (fun i : Fin (qtrSet D ω jl).card => (qtrSet D ω jl).card - (r.val + 1) ≤ i.val), (tl i).val) - δ) ∉ IS_p ∧
            center (-(∑ i ∈ 𝒝.filter (fun i : Fin (qtrSet D ω jl).card => (qtrSet D ω jl).card - (r.val + 1) ≤ i.val), (tl i).val)) ∉ IS_n).card := by
      let castL : Fin (qtrSet D ω jl).card ≃ Fin dl := finCongr hTl_card
      refine 𝒯 (fun h : Equiv.Perm (Fin dl) => (castL.trans h).trans eL) ?_ ?_
      · intro h hh
        rw [𝒳, 𝒜] at hh ⊢
        refine ⟨𝒞 _, fun r => ?_⟩
        have hnot := hh.2
        have hsum_eq : ∑ i ∈ 𝒝.filter (fun i : Fin (qtrSet D ω jl).card => (qtrSet D ω jl).card - (r.val + 1) ≤ i.val),
            (((castL.trans h).trans eL) i).val =
            ∑ t ∈ 𝒝.filter (fun t : Fin (D rl).card => (D rl).card - (r.val + 1) ≤ t.val), ((actL h ω) rl t).val := by
          refine 𝓏 (fun i hi => ⟨dl_start + i.val, by dsimp only [dl] at *; omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            have hgei := (𝒜.mp hi).2
            simp only [𝒜, 𝒞, true_and]
            dsimp only [dl] at *; omega
          · intro a _ b _ e; have := congrArg Fin.val e; dsimp only at this; exact Fin.ext (by omega)
          · intro t ht
            have hget := (𝒜.mp ht).2
            have ht_ge : dl_start ≤ t.val := by dsimp only [dl] at hK_le_dl; have := r.isLt; omega
            refine ⟨⟨t.val - dl_start, by omega⟩, ?_, by apply Fin.ext; dsimp only; omega⟩
            simp only [𝒜, 𝒞, true_and]; dsimp only [dl] at *; omega
          · intro i hi
            dsimp only [actL, Equiv.coe_fn_mk]; rw [𝓌]
            change (eL (h (castL i))).val = (ω rl (extendSuffix hdl_start_le h ⟨dl_start + i.val, _⟩)).val
            have hc : castL i = ⟨i.val, by omega⟩ := Fin.ext rfl
            rw [hc]
            have hgei : dl_start ≤ dl_start + i.val := by omega
            have hsub : (⟨dl_start + i.val - dl_start, by omega⟩ : Fin dl) = ⟨i.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [eL, extendSuffix, Equiv.coe_fn_mk, hgei, dite_true, Equiv.ofBijective_apply, hsub]
        rw [hsum_eq]
        constructor
        · intro hm; exact hnot ⟨r, Or.inl hm⟩
        · intro hm; exact hnot ⟨r, Or.inr hm⟩
      · intro h₁ _ h₂ _ heq
        ext i
        have h1 := congrArg (fun f => eL.symm (f (castL.symm i))) heq
        simpa using congrArg Fin.val h1
    rw [𝓫, 𝓉] at hge
    have hge' : 3 * (qtrSet D ω jl).card.factorial ≤
        4 * (𝒝.filter fun h : Equiv.Perm (Fin dl) => ¬ badLastΩ (actL h ω)).card := by
      rw [hTl_card]; exact hge
    exact le_trans hge' (𝒨 4 hcard_good)
  ·
    intro i j hij hj hprop sL sR SL SR hSL_c hSR_c hSL_t hSL_f hSR_t hSR_f hdisj_LR hzero
    have hsL_ok : sL = true → 0 < i := fun h => (hSL_t h).1
    have hsR_ok : sR = true → j + 1 < 4 * s := fun h => (hSR_t h).1
    let x : Fin (4 * s) × Fin (4 * s) × Bool × Bool := (⟨i, by omega⟩, ⟨j, hj⟩, sL, sR)
    have hx_mem : x ∈ EvI_tuples := 𝒜.mpr
      ⟨𝓐.mpr ⟨𝒞 _, 𝓐.mpr ⟨𝒞 _,
        𝓐.mpr ⟨𝒞 _, 𝒞 _⟩⟩⟩, hij, hprop, hsL_ok, hsR_ok⟩
    let ℓL : Fin (4 * s) := if h : sL = true then ⟨i - 1, by have := hsL_ok h; omega⟩ else ⟨i, by omega⟩
    let ℓR : Fin (4 * s) := if h : sR = true then ⟨j + 1, by have := hsR_ok h; omega⟩ else ⟨j, hj⟩
    have hSL_sub : SL ⊆ qtrSet D ω ℓL := by
      cases hsL : sL
      · simp only [ℓL, hsL, 𝓢, ↓reduceDIte]; exact hSL_f hsL
      · simp only [ℓL, hsL, ↓reduceDIte]; exact (hSL_t hsL).2
    have hSR_sub : SR ⊆ qtrSet D ω ℓR := by
      cases hsR : sR
      · simp only [ℓR, hsR, 𝓢, ↓reduceDIte]; exact hSR_f hsR
      · simp only [ℓR, hsR, ↓reduceDIte]; exact (hSR_t hsR).2
    let JL := (qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)).filter fun t => (ω (blkIdx ℓL) t).val ∈ SL
    let JR := (qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)).filter fun t => (ω (blkIdx ℓR) t).val ∈ SR
    have hJL_img : JL.image (fun t => (ω (blkIdx ℓL) t).val) = SL := by
      ext z; simp only [JL, 𝒠, 𝒜]
      constructor
      · rintro ⟨t, ⟨_, ht⟩, rfl⟩; exact ht
      · intro hz; rcases 𝒠.mp (hSL_sub hz) with ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, hz⟩, rfl⟩
    have hJR_img : JR.image (fun t => (ω (blkIdx ℓR) t).val) = SR := by
      ext z; simp only [JR, 𝒠, 𝒜]
      constructor
      · rintro ⟨t, ⟨_, ht⟩, rfl⟩; exact ht
      · intro hz; rcases 𝒠.mp (hSR_sub hz) with ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, hz⟩, rfl⟩
    have hJL_card : JL.card = SL.card := by
      rw [← hJL_img, 𝓁 (fun a _ b _ e => (ω (blkIdx ℓL)).injective (Subtype.ext e))]
    have hJR_card : JR.card = SR.card := by
      rw [← hJR_img, 𝓁 (fun a _ b _ e => (ω (blkIdx ℓR)).injective (Subtype.ext e))]
    have hJL_sum : ∑ t ∈ JL, (ω (blkIdx ℓL) t).val = ∑ z ∈ SL, z := by
      rw [← hJL_img, 𝓑 (fun a _ b _ e => (ω (blkIdx ℓL)).injective (Subtype.ext e))]
    have hJR_sum : ∑ t ∈ JR, (ω (blkIdx ℓR) t).val = ∑ z ∈ SR, z := by
      rw [← hJR_img, 𝓑 (fun a _ b _ e => (ω (blkIdx ℓR)).injective (Subtype.ext e))]
    apply hnotI
    refine 𝓇.mpr ⟨x, hx_mem, ?_⟩
    dsimp only [BadI_tup]; rw [dif_pos hx_mem]
    refine 𝓇.mpr ⟨(JL, JR), ?_, ?_⟩
    · simp only [𝒜, 𝓐, 𝓆]
      refine ⟨⟨⟨𝔷 _ _, by omega⟩, ⟨𝔷 _ _, by omega⟩⟩, ?_⟩
      intro hEq hij_eq hsL_f hsR_f
      rw [𝒢]
      intro t ht1 ht2
      rcases 𝔆.mp ht1 with ⟨u, hu, rfl⟩
      have huSL : (ω (blkIdx ℓL) u).val ∈ SL := (𝒜.mp hu).2
      have htSR : (ω (blkIdx ℓR) (castIdx D hEq u)).val ∈ SR := (𝒜.mp ht2).2
      have hsame_fn : ∀ (b₁ b₂ : Fin s) (he : b₁ = b₂) (u' : Fin (D b₁).card),
          (ω b₁ u').val = (ω b₂ (castIdx D he u')).val := by
        intro b₁ b₂ he u'; subst he; simp [castIdx]
      have hsame := hsame_fn _ _ hEq u
      exact 𝒢.mp (hdisj_LR hij_eq hsL_f hsR_f) huSL (hsame ▸ htSR)
    · rw [𝒜]
      refine ⟨𝒞 _, ?_⟩
      rw [zero_add, hJL_sum, hJR_sum]
      exact hzero
  ·
    intro z hz j hj sR SR hSR_c hSR_sub hzero
    let x : ℤ × Fin (4 * s) × Bool := (z, ⟨j, by omega⟩, sR)
    have hx_mem : x ∈ EvIIL_tuples := 𝓐.mpr ⟨hz, 𝓐.mpr
      ⟨𝒜.mpr ⟨𝒞 _, hj⟩, 𝒞 _⟩⟩
    let ℓR : Fin (4 * s) := if sR then ⟨j + 1, hj⟩ else ⟨j, by omega⟩
    have hSR_sub' : SR ⊆ qtrSet D ω ℓR := by cases sR <;> simpa [ℓR] using hSR_sub
    let JR := (qtrIndices (D (blkIdx ℓR)).card (qtrIdx ℓR)).filter fun t => (ω (blkIdx ℓR) t).val ∈ SR
    have hJR_img : JR.image (fun t => (ω (blkIdx ℓR) t).val) = SR := by
      ext w; simp only [JR, 𝒠, 𝒜]
      constructor
      · rintro ⟨t, ⟨_, ht⟩, rfl⟩; exact ht
      · intro hw; rcases 𝒠.mp (hSR_sub' hw) with ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, hw⟩, rfl⟩
    have hJR_card : JR.card = SR.card := by
      rw [← hJR_img, 𝓁 (fun a _ b _ e => (ω (blkIdx ℓR)).injective (Subtype.ext e))]
    have hJR_sum : ∑ t ∈ JR, (ω (blkIdx ℓR) t).val = ∑ w ∈ SR, w := by
      rw [← hJR_img, 𝓑 (fun a _ b _ e => (ω (blkIdx ℓR)).injective (Subtype.ext e))]
    apply hnotIIL
    refine 𝓇.mpr ⟨x, hx_mem, ?_⟩
    dsimp only [BadIIL_tup]; rw [dif_pos hj]
    refine 𝓇.mpr ⟨JR, 𝒜.mpr ⟨𝓆.mpr (𝔷 _ _), by omega⟩, ?_⟩
    rw [𝒜]
    refine ⟨𝒞 _, ?_⟩
    simp only [𝔇, true_and, 𝓢, ↓reduceIte, 𝒴, neg_zero, add_zero]
    rw [hJR_sum]; exact hzero
  ·
    intro z hz i hi0 hi sL SL hSL_c hSL_sub hzero
    let x : ℤ × Fin (4 * s) × Bool := (z, ⟨i, hi⟩, sL)
    have hx_mem : x ∈ EvIIR_tuples := 𝓐.mpr ⟨hz, 𝓐.mpr
      ⟨𝒜.mpr ⟨𝒞 _, hi0⟩, 𝒞 _⟩⟩
    let ℓL : Fin (4 * s) := if sL then ⟨i - 1, by omega⟩ else ⟨i, hi⟩
    have hSL_sub' : SL ⊆ qtrSet D ω ℓL := by cases sL <;> simpa [ℓL] using hSL_sub
    let JL := (qtrIndices (D (blkIdx ℓL)).card (qtrIdx ℓL)).filter fun t => (ω (blkIdx ℓL) t).val ∈ SL
    have hJL_img : JL.image (fun t => (ω (blkIdx ℓL) t).val) = SL := by
      ext w; simp only [JL, 𝒠, 𝒜]
      constructor
      · rintro ⟨t, ⟨_, ht⟩, rfl⟩; exact ht
      · intro hw; rcases 𝒠.mp (hSL_sub' hw) with ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, hw⟩, rfl⟩
    have hJL_card : JL.card = SL.card := by
      rw [← hJL_img, 𝓁 (fun a _ b _ e => (ω (blkIdx ℓL)).injective (Subtype.ext e))]
    have hJL_sum : ∑ t ∈ JL, (ω (blkIdx ℓL) t).val = ∑ w ∈ SL, w := by
      rw [← hJL_img, 𝓑 (fun a _ b _ e => (ω (blkIdx ℓL)).injective (Subtype.ext e))]
    apply hnotIIR
    refine 𝓇.mpr ⟨x, hx_mem, ?_⟩
    dsimp only [BadIIR_tup]; rw [dif_pos hi0]
    refine 𝓇.mpr ⟨JL, 𝒜.mpr ⟨𝓆.mpr (𝔷 _ _), by omega⟩, ?_⟩
    rw [𝒜]
    refine ⟨𝒞 _, ?_⟩
    have hfilt : (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ 4 * s - 1) =
        (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val) := by
      ext ℓ; simp only [𝒜, 𝒞, true_and, and_iff_left_iff_imp]; intro _; have := ℓ.isLt; omega
    dsimp only [x]
    simp only [hfilt, 𝓢, ↓reduceIte, 𝒴, neg_zero, add_zero]
    rw [hJL_sum]; exact hzero

def firstQtr {s : ℕ} (hs : 3 ≤ s) : Fin (4 * s) := ⟨0, by omega⟩
def lastQtr {s : ℕ} (hs : 3 ≤ s) : Fin (4 * s) := ⟨4 * s - 1, by omega⟩
def pairLeft {s : ℕ} (r : Fin (2 * s - 1)) : Fin (4 * s) := ⟨2 * r.val + 1, by omega⟩
def pairRight {s : ℕ} (r : Fin (2 * s - 1)) : Fin (4 * s) := ⟨2 * r.val + 2, by omega⟩

lemma step2_exists_good_orderings {k m K s A_card : ℕ}
    (hs : 3 ≤ s) (_hA_pos : 1 ≤ A_card)
    (_h4K2 : 4 * K ^ 2 ≤ m / 2) (h4000K : 4000 * K ≤ m / 2)
    (htype2 : 2 * A_card ^ 2 < 4000 ^ K)
    (T : Fin (4 * s) → Finset (ZMod k))
    (hT_ge : ∀ ℓ : Fin (4 * s), m / 2 ≤ (T ℓ).card)
    (h_pow_choose : ∀ N r : ℕ, r ≤ N → N ^ r ≤ N.choose r * r ^ r)
    (h_choose_mid : ∀ {N K' k' : ℕ}, K' ≤ k' → k' ≤ N - K' → N.choose K' ≤ N.choose k')
    (h_anti : ∀ (ℓ : Fin (4 * s)) (I : Finset (Fin (T ℓ).card)) (x : ZMod k),
      (𝒝.filter fun σ : Fin (T ℓ).card ≃ T ℓ => (∑ i ∈ I, (σ i).val) = x).card *
        (T ℓ).card.choose I.card ≤ (T ℓ).card.factorial)
    (h_perm_count : ∀ (ℓ : Fin (4 * s)) (F : Finset (ZMod k)), F.card ≤ K →
      (T ℓ).card.factorial ≤ 2 * (𝒝.filter fun v : Fin (T ℓ).card ≃ T ℓ =>
        ∀ b : ℕ, 1 ≤ b → b ≤ K →
          (∑ j ∈ 𝒝.filter (fun j : Fin (T ℓ).card => j.val < b), (v j).val) ∉ F).card)
    (Acc0 : Finset (Fin (T (firstQtr hs)).card ≃ T (firstQtr hs)))
    (hAcc0 : 3 * (T (firstQtr hs)).card.factorial ≤ 4 * Acc0.card)
    (AccLast : Finset (Fin (T (lastQtr hs)).card ≃ T (lastQtr hs)))
    (hAccLast : 3 * (T (lastQtr hs)).card.factorial ≤ 4 * AccLast.card)
    (p_len : ℕ) (sideSum : ℕ → ℕ → ZMod k) :
    ∃ t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ,
      t (firstQtr hs) ∈ Acc0 ∧
      t (lastQtr hs) ∈ AccLast ∧
      (∀ r : Fin (2 * s - 1),
        ∀ a b : ℕ, 1 ≤ a → a ≤ K → 1 ≤ b → b ≤ K →
          (∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨2 * r.val + 1, by omega⟩).card =>
              (T ⟨2 * r.val + 1, by omega⟩).card - a ≤ i.val), (t ⟨2 * r.val + 1, by omega⟩ i).val) +
          (∑ j ∈ 𝒝.filter (fun j : Fin (T ⟨2 * r.val + 2, by omega⟩).card =>
              j.val < b), (t ⟨2 * r.val + 2, by omega⟩ j).val) ≠ 0) ∧
      (∀ a b : ℕ, a < b → b ≤ A_card →
        (∃ ℓ : Fin (4 * s), K ≤ (blkSlice p_len T a b ℓ).card ∧ (blkSlice p_len T a b ℓ).card ≤ (T ℓ).card - K) →
        sideSum a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T a b ℓ, (t ℓ i).val ≠ 0) := by
  classical
  have h4000_le : 4000 ^ K ≤ (m / 2).choose K := by
    by_cases hK0 : K = 0
    · subst hK0; simp
    have hKpos : 0 < K := 𝔚 hK0
    have hpc := h_pow_choose (m / 2) K (by omega)
    have hmul : 4000 ^ K * K ^ K ≤ (m / 2).choose K * K ^ K := by
      rw [← mul_pow]
      exact le_trans (𝕠 h4000K K) hpc
    exact 𝓒 hmul (pow_pos hKpos K)
  let PermPair (r : Fin (2 * s - 1)) :
      Finset ((Fin (T (pairLeft r)).card ≃ T (pairLeft r)) ×
              (Fin (T (pairRight r)).card ≃ T (pairRight r))) :=
    𝒝.filter fun uv =>
      ∀ a b : ℕ, 1 ≤ a → a ≤ K → 1 ≤ b → b ≤ K →
        (∑ i ∈ 𝒝.filter (fun i : Fin (T (pairLeft r)).card =>
            (T (pairLeft r)).card - a ≤ i.val), (uv.1 i).val) +
        (∑ j ∈ 𝒝.filter (fun j : Fin (T (pairRight r)).card =>
            j.val < b), (uv.2 j).val) ≠ 0
  have hPermPair_lb : ∀ r : Fin (2 * s - 1),
      (T (pairLeft r)).card.factorial * (T (pairRight r)).card.factorial ≤
      2 * (PermPair r).card := by
    intro r
    let ℓ₁ : Fin (4 * s) := pairLeft r
    let ℓ₂ : Fin (4 * s) := pairRight r
    have hcard_prod : (PermPair r).card =
        ∑ u : Fin (T ℓ₁).card ≃ T ℓ₁,
          (𝒝.filter fun v : Fin (T ℓ₂).card ≃ T ℓ₂ =>
            ∀ a b : ℕ, 1 ≤ a → a ≤ K → 1 ≤ b → b ≤ K →
              (∑ i ∈ 𝒝.filter (fun i : Fin (T ℓ₁).card => (T ℓ₁).card - a ≤ i.val), (u i).val) +
              (∑ j ∈ 𝒝.filter (fun j : Fin (T ℓ₂).card => j.val < b), (v j).val) ≠ 0).card := by
      simp only [PermPair, 𝔃]
      rw [𝖀]
    rw [hcard_prod, 𝔘]
    have hu_fiber : ∀ u : Fin (T ℓ₁).card ≃ T ℓ₁,
        (T ℓ₂).card.factorial ≤
        2 * (𝒝.filter fun v : Fin (T ℓ₂).card ≃ T ℓ₂ =>
          ∀ a b : ℕ, 1 ≤ a → a ≤ K → 1 ≤ b → b ≤ K →
            (∑ i ∈ 𝒝.filter (fun i : Fin (T ℓ₁).card => (T ℓ₁).card - a ≤ i.val), (u i).val) +
            (∑ j ∈ 𝒝.filter (fun j : Fin (T ℓ₂).card => j.val < b), (v j).val) ≠ 0).card := by
      intro u
      let F : Finset (ZMod k) := (𝒱 K).image fun t =>
        -(∑ i ∈ 𝒝.filter (fun i : Fin (T ℓ₁).card => (T ℓ₁).card - (t + 1) ≤ i.val), (u i).val)
      have hF_card : F.card ≤ K := le_trans 𝒷 (by simp)
      have hpc := h_perm_count ℓ₂ F hF_card
      refine le_trans hpc (𝒨 2 (𝒤 ?_))
      intro v hv
      rw [𝒜] at hv ⊢
      refine ⟨𝒞 _, fun a b ha1 haK hb1 hbK hsum0 => ?_⟩
      have hnotF := hv.2 b hb1 hbK
      apply hnotF
      refine 𝒠.mpr ⟨a - 1, 𝒣.mpr (by omega), ?_⟩
      have ha_eq : a - 1 + 1 = a := by omega
      rw [ha_eq]
      exact (eq_neg_of_add_eq_zero_right hsum0).symm
    have hcard_u : 𝒡 (Fin (T ℓ₁).card ≃ T ℓ₁) = (T ℓ₁).card.factorial := by
      let e : Fin (T ℓ₁).card ≃ T ℓ₁ := 𝓡 (by simp)
      rw [𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm), 𝓫, 𝓉]
    calc (T ℓ₁).card.factorial * (T ℓ₂).card.factorial
        = ∑ _u : Fin (T ℓ₁).card ≃ T ℓ₁, (T ℓ₂).card.factorial := by
          rw [𝓅, 𝓊, hcard_u, smul_eq_mul]
      _ ≤ ∑ u : Fin (T ℓ₁).card ≃ T ℓ₁, 2 * _ := 𝒺 fun u _ => hu_fiber u
  let PairType (r : Fin (2 * s - 1)) : Type :=
    (Fin (T (pairLeft r)).card ≃ T (pairLeft r)) ×
    (Fin (T (pairRight r)).card ≃ T (pairRight r))
  let X : Fin (2 * s + 1) → Type := fun c =>
    if _h0 : c.val = 0 then { t : Fin (T (firstQtr hs)).card ≃ T (firstQtr hs) // t ∈ Acc0 }
    else if _hl : c.val = 2 * s then { t : Fin (T (lastQtr hs)).card ≃ T (lastQtr hs) // t ∈ AccLast }
    else
      let r : Fin (2 * s - 1) := ⟨c.val - 1, by omega⟩
      { uv : PairType r // uv ∈ PermPair r }
  let _instF : ∀ c : Fin (2 * s + 1), Fintype (X c) := fun c => by
    dsimp only [X]; split_ifs <;> infer_instance
  let _instD : ∀ c : Fin (2 * s + 1), DecidableEq (X c) := fun c => by
    dsimp only [X]; split_ifs <;> exact Classical.decEq _
  have hX0 : X ⟨0, by omega⟩ = { t : Fin (T (firstQtr hs)).card ≃ T (firstQtr hs) // t ∈ Acc0 } := by
    dsimp only [X]; rw [dif_pos rfl]
  have hXl : X ⟨2 * s, by omega⟩ = { t : Fin (T (lastQtr hs)).card ≃ T (lastQtr hs) // t ∈ AccLast } := by
    dsimp only [X]; rw [dif_neg (by omega), dif_pos rfl]
  have hXm : ∀ (c : Fin (2 * s + 1)) (hc0 : c.val ≠ 0) (hcl : c.val ≠ 2 * s),
      let r : Fin (2 * s - 1) := ⟨c.val - 1, by omega⟩
      X c = { uv : PairType r // uv ∈ PermPair r } := by
    intro c hc0 hcl; dsimp only [X]; rw [dif_neg hc0, dif_neg hcl]
  let Ω₂ := ∀ c : Fin (2 * s + 1), X c
  have hX_ne : ∀ c : Fin (2 * s + 1), Nonempty (X c) := by
    intro c; dsimp only [X]; split_ifs with h0 hl
    · have hpos : 0 < Acc0.card := by have := 𝔲 (T (firstQtr hs)).card; omega
      obtain ⟨t, ht⟩ := 𝓗.mp hpos; exact ⟨⟨t, ht⟩⟩
    · have hpos : 0 < AccLast.card := by have := 𝔲 (T (lastQtr hs)).card; omega
      obtain ⟨t, ht⟩ := 𝓗.mp hpos; exact ⟨⟨t, ht⟩⟩
    · have hpos : 0 < (PermPair ⟨c.val - 1, by omega⟩).card := by
        have h1 := hPermPair_lb ⟨c.val - 1, by omega⟩
        have hf1 := 𝔲 (T (pairLeft ⟨c.val - 1, by omega⟩)).card
        have hf2 := 𝔲 (T (pairRight ⟨c.val - 1, by omega⟩)).card
        have hprod : 0 < _ * _ := Nat.mul_pos hf1 hf2
        omega
      obtain ⟨uv, huv⟩ := 𝓗.mp hpos; exact ⟨⟨uv, huv⟩⟩
  have hΩ₂_pos : 0 < 𝒡 Ω₂ := 𝖃.mpr ⟨fun c => Classical.choice (hX_ne c)⟩
  let factorOf (ℓ : Fin (4 * s)) : Fin (2 * s + 1) :=
    if ℓ.val = 0 then ⟨0, by omega⟩
    else if ℓ.val = 4 * s - 1 then ⟨2 * s, by omega⟩
    else ⟨(ℓ.val + 1) / 2, by omega⟩
  let getOrd (ω : Ω₂) (ℓ : Fin (4 * s)) : Fin (T ℓ).card ≃ T ℓ :=
    if h0 : ℓ.val = 0 then
      have heq : firstQtr hs = ℓ := Fin.ext h0.symm
      cast (congrArg (fun j => Fin (T j).card ≃ T j) heq) (cast hX0 (ω ⟨0, by omega⟩)).val
    else if hl : ℓ.val = 4 * s - 1 then
      have heq : lastQtr hs = ℓ := Fin.ext hl.symm
      cast (congrArg (fun j => Fin (T j).card ≃ T j) heq) (cast hXl (ω ⟨2 * s, by omega⟩)).val
    else
      let c : Fin (2 * s + 1) := ⟨(ℓ.val + 1) / 2, by omega⟩
      have hc0 : c.val ≠ 0 := by dsimp only [c]; omega
      have hcl : c.val ≠ 2 * s := by dsimp only [c]; omega
      let uv := (cast (hXm c hc0 hcl) (ω c)).val
      if hpar : ℓ.val % 2 = 1 then
        have heq : pairLeft ⟨c.val - 1, by omega⟩ = ℓ := Fin.ext (by dsimp only [pairLeft, c]; omega)
        cast (congrArg (fun j => Fin (T j).card ≃ T j) heq) uv.1
      else
        have heq : pairRight ⟨c.val - 1, by omega⟩ = ℓ := Fin.ext (by dsimp only [pairRight, c]; omega)
        cast (congrArg (fun j => Fin (T j).card ≃ T j) heq) uv.2
  have hgetOrd_ne : ∀ (ω : Ω₂) (c : Fin (2 * s + 1)) (x : X c) (ℓ : Fin (4 * s)),
      factorOf ℓ ≠ c → getOrd (𝒧 ω c x) ℓ = getOrd ω ℓ := by
    intro ω c x ℓ hne
    dsimp only [factorOf] at hne
    dsimp only [getOrd]
    by_cases h0 : ℓ.val = 0
    · rw [if_pos h0] at hne
      rw [dif_pos h0, dif_pos h0, 𝓧 hne]
    · by_cases hl : ℓ.val = 4 * s - 1
      · rw [if_neg h0, if_pos hl] at hne
        rw [dif_neg h0, dif_pos hl, dif_neg h0, dif_pos hl, 𝓧 hne]
      · rw [if_neg h0, if_neg hl] at hne
        rw [dif_neg h0, dif_neg hl, dif_neg h0, dif_neg hl, 𝓧 hne]
  let Pairs := ((𝒱 (A_card + 1)) ×ˢ (𝒱 (A_card + 1))).filter fun p => p.1 < p.2
  have hPairs_card : Pairs.card ≤ A_card ^ 2 := by
    have hbij : Pairs.card ≤ (𝒱 A_card ×ˢ 𝒱 A_card).card := by
      refine 𝒯 (fun p : ℕ × ℕ => (p.1, p.2 - 1)) ?_ ?_
      · intro p hp
        rw [𝒳, 𝒜, 𝓐, 𝒣, 𝒣] at hp
        rw [𝒳, 𝓐, 𝒣, 𝒣]
        dsimp only; omega
      · intro a ha b hb e
        rw [𝒳, 𝒜] at ha hb
        have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; dsimp only at h1 h2
        exact Prod.ext h1 (by omega)
    rw [𝔣, 𝓠, ← sq] at hbij
    exact hbij
  let TypeIIPairs := Pairs.filter fun p =>
    ∃ ℓ : Fin (4 * s), K ≤ (blkSlice p_len T p.1 p.2 ℓ).card ∧ (blkSlice p_len T p.1 p.2 ℓ).card ≤ (T ℓ).card - K
  let BadPair (p : ℕ × ℕ) : Finset Ω₂ :=
    𝒝.filter fun ω : Ω₂ =>
      sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ, (getOrd ω ℓ i).val = 0
  have hBadPair_le : ∀ p ∈ TypeIIPairs, (BadPair p).card * (m / 2).choose K ≤ 2 * 𝒡 Ω₂ := by
    intro p hp
    obtain ⟨ℓ₀, hK_lo, hK_hi⟩ := (𝒜.mp hp).2
    let c := factorOf ℓ₀
    have hchoose_le : (m / 2).choose K ≤ (T ℓ₀).card.choose (blkSlice p_len T p.1 p.2 ℓ₀).card :=
      le_trans (Nat.choose_le_choose K (hT_ge ℓ₀)) (h_choose_mid hK_lo hK_hi)
    apply card_pi_filter_mul_le_two c ((m / 2).choose K)
    intro ω₀
    let OutBlocks := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => factorOf ℓ ≠ c
    let InBlocks := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => factorOf ℓ = c
    let C_out : ZMod k := sideSum p.1 p.2 + ∑ ℓ ∈ OutBlocks, ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ, (getOrd ω₀ ℓ i).val
    have hsplit_sum : ∀ x : X c,
        sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ, (getOrd (𝒧 ω₀ c x) ℓ i).val =
        C_out + ∑ ℓ ∈ InBlocks, ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ, (getOrd (𝒧 ω₀ c x) ℓ i).val := by
      intro x
      have hun : InBlocks ∪ OutBlocks = 𝒝 := by ext ℓ; simp [InBlocks, OutBlocks, em]
      have hdisj : Disjoint InBlocks OutBlocks := by rw [𝓘]; intro ℓ _ h1 h2; exact h2 h1
      rw [← hun, 𝓖 hdisj]
      have hout : ∑ ℓ ∈ OutBlocks, ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ, (getOrd (𝒧 ω₀ c x) ℓ i).val =
          ∑ ℓ ∈ OutBlocks, ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ, (getOrd ω₀ ℓ i).val := 𝒼 rfl fun ℓ hℓ => by rw [hgetOrd_ne ω₀ c x ℓ (𝒜.mp hℓ).2]
      rw [hout]; dsimp only [C_out]; abel
    by_cases h0 : ℓ₀.val = 0
    · have hc0 : c = ⟨0, by omega⟩ := by dsimp only [c, factorOf]; rw [if_pos h0]
      have hIn_eq : InBlocks = {ℓ₀} := by
        ext ℓ; simp only [InBlocks, 𝒜, 𝒞, true_and, 𝓩]
        constructor
        · intro h; dsimp only [factorOf] at h; rw [hc0] at h
          split_ifs at h with h1 h2
          · exact Fin.ext (by omega)
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; omega
        · rintro rfl; rfl
      have hℓ₀_eq : ℓ₀ = firstQtr hs := Fin.ext h0
      have hcard_Xc : (T (firstQtr hs)).card.factorial ≤ 2 * 𝒡 (X c) := by
        have heq : 𝒡 (X c) = Acc0.card := by
          rw [hc0, 𝓛 (Equiv.cast hX0), 𝔉]
        rw [heq]; omega
      have hcount_le : (𝒝.filter fun x : X c =>
          sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ,
            (getOrd (𝒧 ω₀ c x) ℓ i).val = 0).card * (m / 2).choose K ≤ (T ℓ₀).card.factorial := by
        have hinj : (𝒝.filter fun x : X c =>
            sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ,
              (getOrd (𝒧 ω₀ c x) ℓ i).val = 0).card ≤
            (𝒝.filter fun σ : Fin (T ℓ₀).card ≃ T ℓ₀ =>
              (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₀, (σ i).val) = -C_out).card := by
          refine 𝒯 (fun x : X c => getOrd (𝒧 ω₀ c x) ℓ₀) ?_ ?_
          · intro x hx
            rw [𝒳, 𝒜] at hx ⊢
            refine ⟨𝒞 _, ?_⟩
            have h1 := hx.2
            rw [hsplit_sum x, hIn_eq, 𝔵] at h1
            exact eq_neg_of_add_eq_zero_right h1
          · intro x₁ _ x₂ _ heq
            dsimp only [getOrd] at heq
            rw [dif_pos h0, dif_pos h0] at heq
            have h1 : (cast hX0 (𝒧 ω₀ c x₁ ⟨0, by omega⟩)).val =
                (cast hX0 (𝒧 ω₀ c x₂ ⟨0, by omega⟩)).val := by
              subst hℓ₀_eq; exact heq
            have h2 : cast hX0 (𝒧 ω₀ c x₁ ⟨0, by omega⟩) =
                cast hX0 (𝒧 ω₀ c x₂ ⟨0, by omega⟩) := Subtype.ext h1
            have h3 : 𝒧 ω₀ c x₁ ⟨0, by omega⟩ = 𝒧 ω₀ c x₂ ⟨0, by omega⟩ :=
              eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq h2).trans (cast_heq _ _)))
            rw [← hc0] at h3; simpa [𝓌] using h3
        calc _ ≤ (𝒝.filter fun σ : Fin (T ℓ₀).card ≃ T ℓ₀ =>
                  (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₀, (σ i).val) = -C_out).card *
                  (T ℓ₀).card.choose (blkSlice p_len T p.1 p.2 ℓ₀).card := 𝔱 hinj hchoose_le
          _ ≤ (T ℓ₀).card.factorial := h_anti ℓ₀ (blkSlice p_len T p.1 p.2 ℓ₀) (-C_out)
      rw [hℓ₀_eq] at hcount_le
      exact le_trans hcount_le hcard_Xc
    · by_cases hl : ℓ₀.val = 4 * s - 1
      · have hcl : c = ⟨2 * s, by omega⟩ := by dsimp only [c, factorOf]; rw [if_neg h0, if_pos hl]
        have hIn_eq : InBlocks = {ℓ₀} := by
          ext ℓ; simp only [InBlocks, 𝒜, 𝒞, true_and, 𝓩]
          constructor
          · intro h; dsimp only [factorOf] at h; rw [hcl] at h
            split_ifs at h with h1 h2
            · have := congrArg Fin.val h; dsimp only at this; omega
            · exact Fin.ext (by omega)
            · have := congrArg Fin.val h; dsimp only at this; omega
          · rintro rfl; rfl
        have hℓ₀_eq : ℓ₀ = lastQtr hs := Fin.ext hl
        have hcard_Xc : (T (lastQtr hs)).card.factorial ≤ 2 * 𝒡 (X c) := by
          have heq : 𝒡 (X c) = AccLast.card := by
            rw [hcl, 𝓛 (Equiv.cast hXl), 𝔉]
          rw [heq]; omega
        have hcount_le : (𝒝.filter fun x : X c =>
            sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ,
              (getOrd (𝒧 ω₀ c x) ℓ i).val = 0).card * (m / 2).choose K ≤ (T ℓ₀).card.factorial := by
          have hinj : (𝒝.filter fun x : X c =>
              sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ,
                (getOrd (𝒧 ω₀ c x) ℓ i).val = 0).card ≤
              (𝒝.filter fun σ : Fin (T ℓ₀).card ≃ T ℓ₀ =>
                (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₀, (σ i).val) = -C_out).card := by
            refine 𝒯 (fun x : X c => getOrd (𝒧 ω₀ c x) ℓ₀) ?_ ?_
            · intro x hx
              rw [𝒳, 𝒜] at hx ⊢
              refine ⟨𝒞 _, ?_⟩
              have h1 := hx.2
              rw [hsplit_sum x, hIn_eq, 𝔵] at h1
              exact eq_neg_of_add_eq_zero_right h1
            · intro x₁ _ x₂ _ heq
              dsimp only [getOrd] at heq
              rw [dif_neg h0, dif_pos hl, dif_neg h0, dif_pos hl] at heq
              have h1 : (cast hXl (𝒧 ω₀ c x₁ ⟨2 * s, by omega⟩)).val =
                  (cast hXl (𝒧 ω₀ c x₂ ⟨2 * s, by omega⟩)).val := by
                subst hℓ₀_eq; exact heq
              have h2 : cast hXl (𝒧 ω₀ c x₁ ⟨2 * s, by omega⟩) =
                  cast hXl (𝒧 ω₀ c x₂ ⟨2 * s, by omega⟩) := Subtype.ext h1
              have h3 : 𝒧 ω₀ c x₁ ⟨2 * s, by omega⟩ = 𝒧 ω₀ c x₂ ⟨2 * s, by omega⟩ :=
                eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq h2).trans (cast_heq _ _)))
              rw [← hcl] at h3; simpa [𝓌] using h3
          calc _ ≤ (𝒝.filter fun σ : Fin (T ℓ₀).card ≃ T ℓ₀ =>
                    (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₀, (σ i).val) = -C_out).card *
                    (T ℓ₀).card.choose (blkSlice p_len T p.1 p.2 ℓ₀).card := 𝔱 hinj hchoose_le
            _ ≤ (T ℓ₀).card.factorial := h_anti ℓ₀ (blkSlice p_len T p.1 p.2 ℓ₀) (-C_out)
        rw [hℓ₀_eq] at hcount_le
        exact le_trans hcount_le hcard_Xc
      ·
        have hc_eq : c = ⟨(ℓ₀.val + 1) / 2, by omega⟩ := by dsimp only [c, factorOf]; rw [if_neg h0, if_neg hl]
        have hc0 : c.val ≠ 0 := by rw [hc_eq]; dsimp only; omega
        have hcl : c.val ≠ 2 * s := by rw [hc_eq]; dsimp only; omega
        have hc_pos : 1 ≤ c.val := 𝔚 hc0
        have hc_lt : c.val < 2 * s := by have := c.isLt; omega
        let r : Fin (2 * s - 1) := ⟨c.val - 1, by omega⟩
        let ℓ₁ : Fin (4 * s) := pairLeft r
        let ℓ₂ : Fin (4 * s) := pairRight r
        have hne12 : ℓ₁ ≠ ℓ₂ := fun h => by have := congrArg Fin.val h; dsimp only [ℓ₁, ℓ₂, pairLeft, pairRight] at this; omega
        have hIn_eq : InBlocks = {ℓ₁, ℓ₂} := by
          ext ℓ; simp only [InBlocks, 𝒜, 𝒞, true_and, 𝒵, 𝓩]
          constructor
          · intro h; dsimp only [factorOf] at h
            split_ifs at h with h1 h2
            · exfalso; exact hc0 (congrArg Fin.val h).symm
            · exfalso; exact hcl (congrArg Fin.val h).symm
            · have hv : (ℓ.val + 1) / 2 = c.val := congrArg Fin.val h
              by_cases hpar : ℓ.val % 2 = 1
              · left; exact Fin.ext (by dsimp only [ℓ₁, pairLeft, r]; omega)
              · right; exact Fin.ext (by dsimp only [ℓ₂, pairRight, r]; omega)
          · rintro (rfl | rfl)
            · dsimp only [factorOf, ℓ₁, pairLeft, r]
              rw [if_neg (by omega), if_neg (by omega)]
              exact Fin.ext (by dsimp only; omega)
            · dsimp only [factorOf, ℓ₂, pairRight, r]
              rw [if_neg (by omega), if_neg (by omega)]
              exact Fin.ext (by dsimp only; omega)
        have hXc_card : (T ℓ₁).card.factorial * (T ℓ₂).card.factorial ≤ 2 * 𝒡 (X c) := by
          have heq : 𝒡 (X c) = (PermPair r).card := by
            rw [𝓛 (Equiv.cast (hXm c hc0 hcl)), 𝔉]
          rw [heq]; exact hPermPair_lb r
        let ProdFull := (Fin (T ℓ₁).card ≃ T ℓ₁) × (Fin (T ℓ₂).card ≃ T ℓ₂)
        let toPair : X c → ProdFull := fun x =>
          (cast (hXm c hc0 hcl) x).val
        have htoPair_inj : 𝓀 toPair := by
          intro x₁ x₂ heq
          have hsub : cast (hXm c hc0 hcl) x₁ = cast (hXm c hc0 hcl) x₂ := Subtype.ext heq
          exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hsub).trans (cast_heq _ _)))
        have hcast_upd1 : ∀ (c₁ : Fin (2 * s + 1)) (hc : c₁ = c)
            (h10 : c₁.val ≠ 0) (h1l : c₁.val ≠ 2 * s) (x : X c),
            HEq (cast (hXm c₁ h10 h1l) (𝒧 ω₀ c x c₁)).val.1 (toPair x).1 := by
          intro c₁ hc h10 h1l x; subst hc; rw [𝓌]
        have hcast_upd2 : ∀ (c₁ : Fin (2 * s + 1)) (hc : c₁ = c)
            (h10 : c₁.val ≠ 0) (h1l : c₁.val ≠ 2 * s) (x : X c),
            HEq (cast (hXm c₁ h10 h1l) (𝒧 ω₀ c x c₁)).val.2 (toPair x).2 := by
          intro c₁ hc h10 h1l x; subst hc; rw [𝓌]
        have hget1 : ∀ x : X c, getOrd (𝒧 ω₀ c x) ℓ₁ = (toPair x).1 := by
          intro x; dsimp only [getOrd]
          have h10 : ℓ₁.val ≠ 0 := by dsimp only [ℓ₁, pairLeft]; omega
          have h1l : ℓ₁.val ≠ 4 * s - 1 := by dsimp only [ℓ₁, pairLeft, r]; omega
          have h1p : ℓ₁.val % 2 = 1 := by dsimp only [ℓ₁, pairLeft]; omega
          rw [dif_neg h10, dif_neg h1l, dif_pos h1p]
          have hce : (⟨(ℓ₁.val + 1) / 2, by omega⟩ : Fin (2 * s + 1)) = c := Fin.ext (by dsimp only [ℓ₁, pairLeft, r]; omega)
          exact eq_of_heq ((cast_heq _ _).trans (hcast_upd1 _ hce (by rw [hce]; exact hc0) (by rw [hce]; exact hcl) x))
        have hget2 : ∀ x : X c, getOrd (𝒧 ω₀ c x) ℓ₂ = (toPair x).2 := by
          intro x; dsimp only [getOrd]
          have h20 : ℓ₂.val ≠ 0 := by dsimp only [ℓ₂, pairRight]; omega
          have h2l : ℓ₂.val ≠ 4 * s - 1 := by dsimp only [ℓ₂, pairRight, r]; omega
          have h2p : ¬ (ℓ₂.val % 2 = 1) := by dsimp only [ℓ₂, pairRight]; omega
          rw [dif_neg h20, dif_neg h2l, dif_neg h2p]
          have hce : (⟨(ℓ₂.val + 1) / 2, by omega⟩ : Fin (2 * s + 1)) = c := Fin.ext (by dsimp only [ℓ₂, pairRight, r]; omega)
          exact eq_of_heq ((cast_heq _ _).trans (hcast_upd2 _ hce (by rw [hce]; exact hc0) (by rw [hce]; exact hcl) x))
        have hrelax : (𝒝.filter fun x : X c =>
            sideSum p.1 p.2 + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ,
              (getOrd (𝒧 ω₀ c x) ℓ i).val = 0).card ≤
            (𝒝.filter fun uv : ProdFull =>
              C_out + (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (uv.1 i).val) +
                      (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (uv.2 i).val) = 0).card := by
          refine 𝒯 toPair ?_ (fun a _ b _ e => htoPair_inj e)
          intro x hx
          rw [𝒳, 𝒜] at hx ⊢
          refine ⟨𝒞 _, ?_⟩
          have h1 := hx.2
          rw [hsplit_sum x, hIn_eq, 𝕐 hne12, hget1 x, hget2 x] at h1
          simpa [add_assoc] using h1
        have hℓ₀_mem : ℓ₀ = ℓ₁ ∨ ℓ₀ = ℓ₂ := by
          have : ℓ₀ ∈ InBlocks := 𝒜.mpr ⟨𝒞 _, rfl⟩
          rw [hIn_eq, 𝒵, 𝓩] at this
          exact this
        have hfull_bound : (𝒝.filter fun uv : ProdFull =>
            C_out + (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (uv.1 i).val) +
                    (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (uv.2 i).val) = 0).card * (m / 2).choose K ≤
            (T ℓ₁).card.factorial * (T ℓ₂).card.factorial := by
          rcases hℓ₀_mem with h1 | h2
          ·
            have hch1 : (m / 2).choose K ≤ (T ℓ₁).card.choose (blkSlice p_len T p.1 p.2 ℓ₁).card := h1 ▸ hchoose_le
            have hsum_v : (𝒝.filter fun uv : ProdFull =>
                C_out + (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (uv.1 i).val) +
                        (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (uv.2 i).val) = 0).card =
                ∑ v : Fin (T ℓ₂).card ≃ T ℓ₂,
                  (𝒝.filter fun u : Fin (T ℓ₁).card ≃ T ℓ₁ =>
                    (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (u i).val) =
                    -(C_out + ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (v i).val)).card := by
              simp only [𝔃]
              rw [𝕄]
              refine 𝒼 rfl fun v _ => 𝒼 rfl fun u _ => ?_
              have hiff : C_out + (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (u i).val) +
                  (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (v i).val) = 0 ↔
                  (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (u i).val) =
                  -(C_out + ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (v i).val) := by
                constructor <;> intro h
                · exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
                · rw [h]; abel
              simp [hiff]
            have hcard_v : 𝒡 (Fin (T ℓ₂).card ≃ T ℓ₂) = (T ℓ₂).card.factorial := by
              let e : Fin (T ℓ₂).card ≃ T ℓ₂ := 𝓡 (by simp)
              rw [𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm), 𝓫, 𝓉]
            rw [hsum_v, 𝓜]
            calc ∑ v : Fin (T ℓ₂).card ≃ T ℓ₂, _ * (m / 2).choose K
                ≤ ∑ v : Fin (T ℓ₂).card ≃ T ℓ₂, _ * (T ℓ₁).card.choose (blkSlice p_len T p.1 p.2 ℓ₁).card := 𝒺 fun v _ => 𝒨 _ hch1
              _ ≤ ∑ _v : Fin (T ℓ₂).card ≃ T ℓ₂, (T ℓ₁).card.factorial := 𝒺 fun v _ => h_anti ℓ₁ _ _
              _ = (T ℓ₂).card.factorial * (T ℓ₁).card.factorial := by
                  rw [𝓅, 𝓊, hcard_v, smul_eq_mul]
              _ = (T ℓ₁).card.factorial * (T ℓ₂).card.factorial := mul_comm _ _
          ·
            have hch2 : (m / 2).choose K ≤ (T ℓ₂).card.choose (blkSlice p_len T p.1 p.2 ℓ₂).card := h2 ▸ hchoose_le
            have hsum_u : (𝒝.filter fun uv : ProdFull =>
                C_out + (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (uv.1 i).val) +
                        (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (uv.2 i).val) = 0).card =
                ∑ u : Fin (T ℓ₁).card ≃ T ℓ₁,
                  (𝒝.filter fun v : Fin (T ℓ₂).card ≃ T ℓ₂ =>
                    (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (v i).val) =
                    -(C_out + ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (u i).val)).card := by
              simp only [𝔃]
              rw [𝖀]
              refine 𝒼 rfl fun u _ => 𝒼 rfl fun v _ => ?_
              have hiff : C_out + (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (u i).val) +
                  (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (v i).val) = 0 ↔
                  (∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₂, (v i).val) =
                  -(C_out + ∑ i ∈ blkSlice p_len T p.1 p.2 ℓ₁, (u i).val) := by
                constructor <;> intro h
                · exact eq_neg_of_add_eq_zero_right h
                · rw [h]; abel
              simp [hiff]
            have hcard_u : 𝒡 (Fin (T ℓ₁).card ≃ T ℓ₁) = (T ℓ₁).card.factorial := by
              let e : Fin (T ℓ₁).card ≃ T ℓ₁ := 𝓡 (by simp)
              rw [𝓛 (Equiv.equivCongr (Equiv.refl _) e.symm), 𝓫, 𝓉]
            rw [hsum_u, 𝓜]
            calc ∑ u : Fin (T ℓ₁).card ≃ T ℓ₁, _ * (m / 2).choose K
                ≤ ∑ u : Fin (T ℓ₁).card ≃ T ℓ₁, _ * (T ℓ₂).card.choose (blkSlice p_len T p.1 p.2 ℓ₂).card := 𝒺 fun u _ => 𝒨 _ hch2
              _ ≤ ∑ _u : Fin (T ℓ₁).card ≃ T ℓ₁, (T ℓ₂).card.factorial := 𝒺 fun u _ => h_anti ℓ₂ _ _
              _ = (T ℓ₁).card.factorial * (T ℓ₂).card.factorial := by
                  rw [𝓅, 𝓊, hcard_u, smul_eq_mul]
        exact le_trans (𝒥 _ hrelax) (le_trans hfull_bound hXc_card)
  let BadAll : Finset Ω₂ := TypeIIPairs.biUnion BadPair
  have hBadAll_lt : BadAll.card < (𝒝 : Finset Ω₂).card := by
    have hmul : BadAll.card * (m / 2).choose K < (𝒝 : Finset Ω₂).card * (m / 2).choose K := by
      have h1 : BadAll.card * (m / 2).choose K ≤ TypeIIPairs.card * (2 * 𝒡 Ω₂) := by
        calc BadAll.card * (m / 2).choose K
            ≤ (∑ p ∈ TypeIIPairs, (BadPair p).card) * (m / 2).choose K := 𝒥 _ 𝓦
          _ = ∑ p ∈ TypeIIPairs, (BadPair p).card * (m / 2).choose K := 𝓜 _ _ _
          _ ≤ ∑ _p ∈ TypeIIPairs, (2 * 𝒡 Ω₂) := 𝒺 hBadPair_le
          _ = TypeIIPairs.card * (2 * 𝒡 Ω₂) := by rw [𝓅, smul_eq_mul]
      have hTP_le : TypeIIPairs.card ≤ A_card ^ 2 := le_trans (𝔛 _ _) hPairs_card
      have h2 : TypeIIPairs.card * (2 * 𝒡 Ω₂) ≤ (2 * A_card ^ 2) * 𝒡 Ω₂ := by
        calc TypeIIPairs.card * (2 * 𝒡 Ω₂) = (2 * TypeIIPairs.card) * 𝒡 Ω₂ := by ring
          _ ≤ (2 * A_card ^ 2) * 𝒡 Ω₂ := 𝒥 _ (𝒨 2 hTP_le)
      have h3 : (2 * A_card ^ 2) * 𝒡 Ω₂ < 4000 ^ K * 𝒡 Ω₂ :=
        Nat.mul_lt_mul_of_pos_right htype2 hΩ₂_pos
      have h4 : 4000 ^ K * 𝒡 Ω₂ ≤ (m / 2).choose K * 𝒡 Ω₂ := 𝒥 _ h4000_le
      rw [𝓊, mul_comm (𝒡 Ω₂)]
      exact lt_of_le_of_lt (le_trans h1 h2) (lt_of_lt_of_le h3 h4)
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hne : ((𝒝 : Finset Ω₂) \ BadAll).Nonempty := by
    rw [← 𝓗, 𝓬, 𝓥.mpr (𝓭 _)]
    omega
  obtain ⟨ω, hω⟩ := hne
  rw [𝓂] at hω
  refine ⟨getOrd ω, ?_, ?_, ?_, ?_⟩
  · dsimp only [getOrd]; rw [dif_pos (show (firstQtr hs).val = 0 by rfl)]
    exact (cast hX0 (ω ⟨0, by omega⟩)).2
  · dsimp only [getOrd]; rw [dif_neg (show (lastQtr hs).val ≠ 0 by dsimp only [lastQtr]; omega),
      dif_pos (show (lastQtr hs).val = 4 * s - 1 by rfl)]
    exact (cast hXl (ω ⟨2 * s, by omega⟩)).2
  · intro r a b ha1 haK hb1 hbK
    let c : Fin (2 * s + 1) := ⟨r.val + 1, by omega⟩
    have hc0 : c.val ≠ 0 := by dsimp only [c]; omega
    have hcl : c.val ≠ 2 * s := by dsimp only [c]; omega
    let uv := cast (hXm c hc0 hcl) (ω c)
    have hcr : (⟨c.val - 1, by omega⟩ : Fin (2 * s - 1)) = r := Fin.ext (by dsimp only [c]; omega)
    have hcast_c1 : ∀ (c₁ : Fin (2 * s + 1)) (hc : c₁ = c) (h10 : c₁.val ≠ 0) (h1l : c₁.val ≠ 2 * s),
        HEq (cast (hXm c₁ h10 h1l) (ω c₁)).val.1 uv.val.1 := by
      intro c₁ hc h10 h1l; subst hc; exact HEq.rfl
    have hcast_c2 : ∀ (c₁ : Fin (2 * s + 1)) (hc : c₁ = c) (h10 : c₁.val ≠ 0) (h1l : c₁.val ≠ 2 * s),
        HEq (cast (hXm c₁ h10 h1l) (ω c₁)).val.2 uv.val.2 := by
      intro c₁ hc h10 h1l; subst hc; exact HEq.rfl
    have h1 : HEq (getOrd ω (pairLeft r)) uv.val.1 := by
      dsimp only [getOrd]
      rw [dif_neg (by dsimp only [pairLeft]; omega), dif_neg (by dsimp only [pairLeft]; omega),
        dif_pos (by dsimp only [pairLeft]; omega)]
      have hce : (⟨((pairLeft r).val + 1) / 2, by dsimp only [pairLeft]; omega⟩ : Fin (2 * s + 1)) = c :=
        Fin.ext (by dsimp only [pairLeft, c]; omega)
      exact (cast_heq _ _).trans (hcast_c1 _ hce (by rw [hce]; exact hc0) (by rw [hce]; exact hcl))
    have h2 : HEq (getOrd ω (pairRight r)) uv.val.2 := by
      dsimp only [getOrd]
      rw [dif_neg (by dsimp only [pairRight]; omega), dif_neg (by dsimp only [pairRight]; omega),
        dif_neg (by dsimp only [pairRight]; omega)]
      have hce : (⟨((pairRight r).val + 1) / 2, by dsimp only [pairRight]; omega⟩ : Fin (2 * s + 1)) = c :=
        Fin.ext (by dsimp only [pairRight, c]; omega)
      exact (cast_heq _ _).trans (hcast_c2 _ hce (by rw [hce]; exact hc0) (by rw [hce]; exact hcl))
    have hgoal : ∀ (r' : Fin (2 * s - 1)) (hr' : r' = r) (uv' : PermPair r')
        (t₁ : Fin (T (pairLeft r)).card ≃ T (pairLeft r))
        (t₂ : Fin (T (pairRight r)).card ≃ T (pairRight r)),
        HEq t₁ uv'.val.1 → HEq t₂ uv'.val.2 →
        (∑ i ∈ 𝒝.filter (fun i : Fin (T (pairLeft r)).card =>
            (T (pairLeft r)).card - a ≤ i.val), (t₁ i).val) +
        (∑ j ∈ 𝒝.filter (fun j : Fin (T (pairRight r)).card =>
            j.val < b), (t₂ j).val) ≠ 0 := by
      intro r' hr' uv' t₁ t₂ ht₁ ht₂
      subst hr'
      rw [eq_of_heq ht₁, eq_of_heq ht₂]
      exact (𝒜.mp uv'.2).2 a b ha1 haK hb1 hbK
    exact hgoal ⟨c.val - 1, by omega⟩ hcr uv _ _ h1 h2
  · intro a b hab hbA htypeII hzero
    apply hω.2
    refine 𝓇.mpr ⟨(a, b), ?_, 𝒜.mpr ⟨𝒞 _, hzero⟩⟩
    exact 𝒜.mpr ⟨𝒜.mpr ⟨𝓐.mpr
      ⟨𝒣.mpr (by omega), 𝒣.mpr (by omega)⟩, hab⟩, htypeII⟩



lemma IsDissociated.subsetSum_ne_zero {k : ℕ} {D : Finset (ZMod k)} (hD : IsDissociated D)
    {S : Finset (ZMod k)} (hS : S ⊆ D) (hne : S.Nonempty) : ∑ x ∈ S, x ≠ 0 :=
  hD.sum_ne_zero hS hne

lemma centerInt_of_int_hk {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hlo : -(k : ℤ) < 2 * n) (hhi : 2 * n ≤ (k : ℤ)) :
    centerInt k (n : ZMod k) = n := by
  have : NeZero k := ⟨by omega⟩
  unfold centerInt
  have hval : ((n : ZMod k).val : ℤ) = n % (k : ℤ) := Ĵ n
  by_cases hn : 0 ≤ n
  · have hvn : ((n : ZMod k).val : ℤ) = n := by rw [hval, ā hn (by omega)]
    rw [if_pos (by omega), hvn]
  · have hmod : n % (k : ℤ) = n + (k : ℤ) := by
      have h1 : (n + (k : ℤ)) % (k : ℤ) = n + (k : ℤ) := ā (by omega) (by omega)
      simpa [Int.add_emod_right] using h1
    have hvn : ((n : ZMod k).val : ℤ) = n + (k : ℤ) := by rw [hval, hmod]
    rw [if_neg (by omega), hvn]; ring

def sideSum {k : ℕ} (p n : List ℤ) (endD a b : ℕ) : ZMod k :=
  (∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val ∧ r.val < b),
      ((p.reverse[r.val]'(by simp [r.isLt]) : ℤ) : ZMod k)) +
  (∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => a ≤ endD + r.val ∧ endD + r.val < b),
      ((n[r.val]'r.isLt : ℤ) : ZMod k))

lemma isSequencing_of_two_sided_valid_equiv {k : ℕ} (A : Finset (ZMod k))
    (a : Fin A.card ≃ {x : ZMod k // x ∈ A})
    (hvalid : ∀ i j : ℕ, i < j → j ≤ A.card → ¬(i = 0 ∧ j = A.card) →
      ∑ r ∈ 𝒝.filter (fun r : Fin A.card => i ≤ r.val ∧ r.val < j), (a r).val ≠ 0) :
    IsSequencing A := by
  refine ⟨a, ?_, ?_⟩
  · intro r₁ r₂ heq
    by_contra hne
    have hdiff : ∀ u v : Fin A.card, u.val < v.val →
        initialSum (fun i => (a i).val) (u.val + 1) = initialSum (fun i => (a i).val) (v.val + 1) → False := by
      intro u v huv heq'
      have hpart : (𝒝 : Finset (Fin A.card)).filter (fun r => r.val < v.val + 1) =
          (𝒝.filter fun r : Fin A.card => r.val < u.val + 1) ∪
          (𝒝.filter fun r : Fin A.card => u.val + 1 ≤ r.val ∧ r.val < v.val + 1) := by
        ext r; simp only [𝒸, 𝒜, 𝒞, true_and]; omega
      have hdisj : Disjoint (𝒝.filter fun r : Fin A.card => r.val < u.val + 1)
          (𝒝.filter fun r : Fin A.card => u.val + 1 ≤ r.val ∧ r.val < v.val + 1) := by
        rw [𝓘]; intro r _ h1 h2; omega
      have hsum : initialSum (fun i => (a i).val) (v.val + 1) =
          initialSum (fun i => (a i).val) (u.val + 1) +
          ∑ r ∈ 𝒝.filter (fun r : Fin A.card => u.val + 1 ≤ r.val ∧ r.val < v.val + 1), (a r).val := by
        unfold initialSum; rw [hpart, 𝓖 hdisj]
      rw [← heq'] at hsum
      exact hvalid (u.val + 1) (v.val + 1) (by omega) (by have := v.isLt; omega) (by omega)
        (by simpa using eq_sub_of_add_eq' hsum.symm)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hdiff r₁ r₂ h heq
    · exact hdiff r₂ r₁ h heq.symm
  · intro i hi
    have hflt : (𝒝 : Finset (Fin A.card)).filter (fun r => r.val < i.val + 1) =
        𝒝.filter (fun r : Fin A.card => 0 ≤ r.val ∧ r.val < i.val + 1) := by ext r; simp
    unfold initialSum; rw [hflt]
    exact hvalid 0 (i.val + 1) (by omega) (by omega) (by omega)

lemma isSequencing_of_smul_unit {k : ℕ} (A : Finset (ZMod k)) (u : (ZMod k)ˣ)
    (hseq : IsSequencing (A.image fun y => (u : ZMod k) * y)) :
    IsSequencing A := by
  let A' := A.image fun y => (u : ZMod k) * y
  have hu_inj : 𝓀 (fun y : ZMod k => (u : ZMod k) * y) := by
    intro a b hab
    have := congrArg (fun z => ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * z) hab
    simpa [← mul_assoc] using this
  have hcard : A.card = A'.card := (𝒦 A hu_inj).symm
  obtain ⟨a', hinj', hnz'⟩ := hseq
  let a : Fin A.card ≃ {x : ZMod k // x ∈ A} :=
    { toFun := fun i =>
        ⟨((u⁻¹ : (ZMod k)ˣ) : ZMod k) * (a' (finCongr hcard i)).val, by
          rcases 𝒠.mp (a' (finCongr hcard i)).2 with ⟨x, hx, hxy⟩
          rw [← hxy]; simpa [← mul_assoc] using hx⟩
      invFun := fun x =>
        (finCongr hcard).symm (a'.symm ⟨(u : ZMod k) * x.val, 𝒰 _ x.2⟩)
      left_inv := fun i => by
        dsimp only
        have hsub : (⟨(u : ZMod k) * (((u⁻¹ : (ZMod k)ˣ) : ZMod k) * (a' (finCongr hcard i)).val),
            by simp only [← mul_assoc, Units.mul_inv, one_mul]; exact (a' (finCongr hcard i)).2⟩ :
            {z // z ∈ A'}) = a' (finCongr hcard i) := by
          apply Subtype.ext; simp [← mul_assoc]
        rw [hsub, a'.symm_apply_apply, (finCongr hcard).symm_apply_apply]
      right_inv := fun x => by apply Subtype.ext; simp [← mul_assoc] }
  have hsum_rel : ∀ j : ℕ, initialSum (fun i => (a i).val) j =
      ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * initialSum (fun i => (a' i).val) j := by
    intro j; unfold initialSum; rw [𝔘]
    refine 𝓏 (fun i _ => finCongr hcard i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; simp only [𝒜, 𝒞, true_and, finCongr_apply, Fin.val_cast] at hi ⊢; exact hi
    · intro x _ y _ e; exact (finCongr hcard).injective e
    · intro r hr
      refine ⟨(finCongr hcard).symm r, ?_, (finCongr hcard).apply_symm_apply r⟩
      simp only [𝒜, 𝒞, true_and] at hr ⊢; simpa using hr
  refine ⟨a, ?_, ?_⟩
  · intro i₁ i₂ heq
    dsimp only at heq; rw [hsum_rel, hsum_rel] at heq
    have hmul := congrArg (fun z => (u : ZMod k) * z) heq
    simp only [← mul_assoc, Units.mul_inv, one_mul] at hmul
    exact (finCongr hcard).injective (hinj' (by simpa using hmul))
  · intro i hi h0
    rw [hsum_rel] at h0
    have hmul := congrArg (fun z => (u : ZMod k) * z) h0
    simp only [← mul_assoc, Units.mul_inv, one_mul, mul_zero] at hmul
    exact hnz' (finCongr hcard i) (by simpa [hcard] using hi) (by simpa using hmul)

lemma isSequencing_of_card_le_one {k : ℕ} (A : Finset (ZMod k)) (hA : A.card ≤ 1) :
    IsSequencing A := by
  let a : Fin A.card ≃ {x : ZMod k // x ∈ A} := 𝓡 (by simp)
  refine ⟨a, fun i₁ i₂ _ => Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega), fun i hi => by omega⟩

lemma sum_filter_rev_suffix {k : ℕ} (p : List ℤ) {a : ℕ} (ha : a ≤ p.length) :
    ∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val),
      ((p.reverse[r.val]'(by simp [r.isLt]) : ℤ) : ZMod k) =
    (((p.take (p.length - a)).sum : ℤ) : ZMod k) := by
  have h1 : ∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val),
      (p.reverse[r.val]'(by simp [r.isLt]) : ℤ) = (p.take (p.length - a)).sum := by
    have htake : (p.take (p.length - a)).sum =
        ∑ j : Fin (p.length - a), p[j.val]'(by have := j.isLt; omega) := by
      have hlen : (p.take (p.length - a)).length = p.length - a := by simp
      rw [← 𝔸 (f := fun j : Fin (p.length - a) => p[j.val]'(by have := j.isLt; omega))]
      congr 1; apply 𝔟 (by simp [hlen]); intro i _ _; simp [𝔯, 𝔕]
    rw [htake]
    refine 𝓏 (fun r hr => ⟨p.length - 1 - r.val, by
      have := (𝒜.mp hr).2; have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒞 _
    · intro r₁ _ r₂ _ e
      have hv := congrArg Fin.val e; dsimp only at hv
      have := r₁.isLt; have := r₂.isLt; exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨p.length - 1 - j.val, by have := j.isLt; omega⟩, ?_, Fin.ext (by dsimp only; have := j.isLt; omega)⟩
      simp only [𝒜, 𝒞, true_and]; have := j.isLt; omega
    · intro r _; simp only [𝖑]
  rw [← h1, 𝕧]

lemma sum_filter_prefix {k : ℕ} (n : List ℤ) {c : ℕ} (hc : c ≤ n.length) :
    ∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => r.val < c),
      ((n[r.val]'r.isLt : ℤ) : ZMod k) =
    (((n.take c).sum : ℤ) : ZMod k) := by
  have h1 : ∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => r.val < c),
      (n[r.val]'r.isLt : ℤ) = (n.take c).sum := by
    have htake : (n.take c).sum =
        ∑ j : Fin c, n[j.val]'(by have := j.isLt; omega) := by
      have hlen : (n.take c).length = c := by simp [hc]
      rw [← 𝔸 (f := fun j : Fin c => n[j.val]'(by have := j.isLt; omega))]
      congr 1; apply 𝔟 (by simp [hlen]); intro i _ _; simp [𝔯, 𝔕]
    rw [htake]
    refine 𝓏 (fun r hr => ⟨r.val, (𝒜.mp hr).2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro _ _; exact 𝒞 _
    · intro r₁ _ r₂ _ e; have hv := congrArg Fin.val e; exact Fin.ext hv
    · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hc⟩, by simp [j.isLt], Fin.ext rfl⟩
  rw [← h1, 𝕧]

lemma isSequencing_of_rectified {k : ℕ} (hk : 2 ≤ k) (A : Finset (ZMod k)) (h0 : (0 : ZMod k) ∉ A)
    (hbd : ∀ x ∈ A, |centerInt k x| * (100 * (A.card + 1 : ℤ)) ≤ (k : ℤ))
    (hgreedy0 : ∀ (sz : ℕ) (P N : Finset ℤ), P.card + N.card = sz →
      (∀ x ∈ P, 0 < x) → (∀ y ∈ N, y < 0) →
      ∃ (p n : List ℤ), p.Nodup ∧ p.toFinset = P ∧ n.Nodup ∧ n.toFinset = N ∧
        ∀ a b : ℕ, a ≤ p.length → b ≤ n.length →
          (a ≠ 0 ∨ b ≠ 0) → (a ≠ p.length ∨ b ≠ n.length) →
          (p.take a).sum + (n.take b).sum ≠ 0) :
    IsSequencing A := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hMpos : (0 : ℤ) < 100 * (A.card + 1 : ℤ) := by positivity
  let P := A.filter fun x => 0 < centerInt k x
  let N := A.filter fun x => centerInt k x < 0
  have hci_ne0 : ∀ x ∈ A, centerInt k x ≠ 0 := fun x hx hcz =>
    h0 ((show x = 0 by rw [← centerInt_cast k x, hcz, Ċ]) ▸ hx)
  have hci_inj : 𝓀 (centerInt k) := fun x y hxy => by
    rw [← centerInt_cast k x, ← centerInt_cast k y, hxy]
  have hPN_disj : Disjoint P N := by rw [𝓘]; intro x _ h1 h2; omega
  have hPN_un : P ∪ N = A := by
    ext x; simp only [P, N, 𝒸, 𝒜]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; rcases lt_or_gt_of_ne (hci_ne0 x hx) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  let PZ := P.image (centerInt k)
  let NZ := N.image (centerInt k)
  have hPZ_pos : ∀ z ∈ PZ, 0 < z := fun z hz => by
    rcases 𝒠.mp hz with ⟨x, hx, rfl⟩; exact (𝒜.mp hx).2
  have hNZ_neg : ∀ z ∈ NZ, z < 0 := fun z hz => by
    rcases 𝒠.mp hz with ⟨x, hx, rfl⟩; exact (𝒜.mp hx).2
  obtain ⟨p, n, hp_nd, hp_fs, hn_nd, hn_fs, hvalid_pn⟩ :=
    hgreedy0 (PZ.card + NZ.card) PZ NZ rfl hPZ_pos hNZ_neg
  have hplen : p.length = P.card := by
    have h1 : p.length = PZ.card := by rw [← hp_fs, 𝒲 hp_nd]
    rw [h1, 𝒦 P hci_inj]
  have hnlen : n.length = N.card := by
    have h1 : n.length = NZ.card := by rw [← hn_fs, 𝒲 hn_nd]
    rw [h1, 𝒦 N hci_inj]
  have hcardA : p.length + n.length = A.card := by
    rw [hplen, hnlen, ← 𝓪 hPN_disj, hPN_un]
  have hsum_abs_lt : ∀ S : Finset ℤ, S ⊆ PZ ∪ NZ → 2 * (∑ z ∈ S, |z|) < (k : ℤ) := by
    intro S hS
    have h1 : (∑ z ∈ S, |z|) * (100 * (A.card + 1 : ℤ)) ≤ (S.card : ℤ) * (k : ℤ) := by
      rw [𝓜]
      calc ∑ z ∈ S, |z| * (100 * (A.card + 1 : ℤ))
          ≤ ∑ _z ∈ S, (k : ℤ) := 𝒺 fun z hz => by
            rcases 𝒸.mp (hS hz) with h | h
            · rcases 𝒠.mp h with ⟨x, hx, rfl⟩; exact hbd x (𝒜.mp hx).1
            · rcases 𝒠.mp h with ⟨x, hx, rfl⟩; exact hbd x (𝒜.mp hx).1
        _ = (S.card : ℤ) * (k : ℤ) := by simp
    have hScard : S.card ≤ A.card := by
      have hun_c : (PZ ∪ NZ).card ≤ A.card := by
        calc (PZ ∪ NZ).card ≤ PZ.card + NZ.card := 𝓈 _ _
          _ = P.card + N.card := by rw [𝒦 _ hci_inj, 𝒦 _ hci_inj]
          _ = A.card := by rw [← 𝓪 hPN_disj, hPN_un]
      exact le_trans (𝒤 hS) hun_c
    have hSz : (S.card : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast hScard
    exact lt_of_mul_lt_mul_right (by nlinarith : (2 * (∑ z ∈ S, |z|)) * (100 * (A.card + 1 : ℤ)) < (k : ℤ) * (100 * (A.card + 1 : ℤ))) (le_of_lt hMpos)
  let L : List ℤ := p.reverse ++ n
  have hL_len : L.length = A.card := by simp [L, hcardA]
  have hL_nd : L.Nodup := by
    rw [𝔮]
    refine ⟨𝖚.mpr hp_nd, hn_nd, fun z hz1 w hw2 heq => ?_⟩
    subst heq
    have h1 := hPZ_pos z (hp_fs ▸ 𝒬.mpr (𝓰.mp hz1))
    have h2 := hNZ_neg z (hn_fs ▸ 𝒬.mpr hw2)
    omega
  have hL_mem : ∀ z ∈ L, (z : ZMod k) ∈ A := fun z hz => by
    rcases 𝓙.mp hz with h1 | h2
    · rcases 𝒠.mp (hp_fs ▸ 𝒬.mpr (𝓰.mp h1)) with ⟨x, hx, rfl⟩
      rw [centerInt_cast]; exact (𝒜.mp hx).1
    · rcases 𝒠.mp (hn_fs ▸ 𝒬.mpr h2) with ⟨x, hx, rfl⟩
      rw [centerInt_cast]; exact (𝒜.mp hx).1
  have hL_inj : ∀ i j : Fin A.card, ((L[i.val]'(by omega) : ℤ) : ZMod k) =
      ((L[j.val]'(by omega) : ℤ) : ZMod k) → i = j := by
    intro i j heq
    have hci : ∀ z ∈ L, centerInt k (z : ZMod k) = z := fun z hz => by
      have hsub : ({z} : Finset ℤ) ⊆ PZ ∪ NZ := by
        rw [𝕮]
        rcases 𝓙.mp hz with h1 | h2
        · exact 𝒩 _ (hp_fs ▸ 𝒬.mpr (𝓰.mp h1))
        · exact 𝒶 _ (hn_fs ▸ 𝒬.mpr h2)
      have hs : 2 * |z| < (k : ℤ) := by simpa using hsum_abs_lt {z} hsub
      exact centerInt_of_int_hk hk (by have := neg_abs_le z; omega) (by have := le_abs_self z; omega)
    have h1 := hci _ (𝒽 (show i.val < L.length by omega))
    have h2 := hci _ (𝒽 (show j.val < L.length by omega))
    rw [heq] at h1
    exact Fin.ext ((𝓽 hL_nd).mp (h1.symm.trans h2))
  let a : Fin A.card ≃ {x : ZMod k // x ∈ A} :=
    Equiv.ofBijective (fun i : Fin A.card => ⟨((L[i.val]'(by omega) : ℤ) : ZMod k), hL_mem _ (𝒽 _)⟩)
      ((𝓃 _).mpr ⟨fun i j e => hL_inj i j (congrArg Subtype.val e), by simp⟩)
  apply isSequencing_of_two_sided_valid_equiv A a
  intro i j hij hjA hprop
  let idxSet : Finset (Fin A.card) := 𝒝.filter fun r => i ≤ r.val ∧ r.val < j
  let S_Z : ℤ := ∑ r ∈ idxSet, L[r.val]'(by omega)
  have hcast_eq : ∑ r ∈ idxSet, (a r).val = (S_Z : ZMod k) := by simp only [S_Z, 𝕧, a, Equiv.ofBijective_apply]
  rw [hcast_eq]
  have hSZ_abs : 2 * |S_Z| < (k : ℤ) := by
    let vals : Finset ℤ := idxSet.image fun r => L[r.val]'(by omega)
    have hvals_sub : vals ⊆ PZ ∪ NZ := fun z hz => by
      rcases 𝒠.mp hz with ⟨r, _, rfl⟩
      rcases 𝓙.mp (𝒽 (show r.val < L.length by omega)) with h1 | h2
      · exact 𝒩 _ (hp_fs ▸ 𝒬.mpr (𝓰.mp h1))
      · exact 𝒶 _ (hn_fs ▸ 𝒬.mpr h2)
    have hinj_r : 𝔪 (fun r : Fin A.card => L[r.val]'(by omega)) (idxSet : Set (Fin A.card)) :=
      fun r₁ _ r₂ _ e => Fin.ext ((𝓽 hL_nd).mp e)
    have htri : |S_Z| ≤ ∑ z ∈ vals, |z| :=
      le_trans (𝔀 _ _) (le_of_eq (𝓑 hinj_r).symm)
    have hlt := hsum_abs_lt vals hvals_sub; omega
  have hSZ_ne0 : S_Z ≠ 0 := by
    by_cases hjp : j ≤ p.length
    · have hpos : ∀ r ∈ idxSet, 0 < L[r.val]'(by omega) := fun r hr => by
        have hrb : r.val < p.length := lt_of_lt_of_le (𝒜.mp hr).2.2 hjp
        have hmem : L[r.val]'(by omega) ∈ p.reverse := by
          dsimp only [L]; rw [𝕿 (by simp [hrb])]; exact 𝒽 _
        exact hPZ_pos _ (hp_fs ▸ 𝒬.mpr (𝓰.mp hmem))
      exact ne_of_gt (𝕲 hpos ⟨⟨i, by omega⟩, by simp [idxSet, hij]⟩)
    · by_cases hip : p.length ≤ i
      · have hneg : ∀ r ∈ idxSet, L[r.val]'(by omega) < 0 := fun r hr => by
          have hra : p.length ≤ r.val := le_trans hip (𝒜.mp hr).2.1
          have hmem : L[r.val]'(by omega) ∈ n := by
            dsimp only [L]; rw [𝕸 (by simp [hra])]; exact 𝒽 _
          exact hNZ_neg _ (hn_fs ▸ 𝒬.mpr hmem)
        exact ne_of_lt (𝕳 hneg ⟨⟨i, by omega⟩, by simp [idxSet, hij]⟩)
      · push Not at hjp hip
        let idxL := idxSet.filter fun r => r.val < p.length
        let idxR := idxSet.filter fun r => p.length ≤ r.val
        have hpart : idxSet = idxL ∪ idxR := by
          ext r; simp only [idxL, idxR, 𝒸, 𝒜]
          constructor
          · intro h
            by_cases hr : r.val < p.length
            · exact Or.inl ⟨h, hr⟩
            · exact Or.inr ⟨h, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint idxL idxR := by rw [𝓘]; intro r _ h1 h2; omega
        have hL_sum : ∑ r ∈ idxL, L[r.val]'(by omega) = (p.take (p.length - i)).sum := by
          have h1 : ∑ r ∈ idxL, L[r.val]'(by omega) =
              ∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => i ≤ r.val),
                p.reverse[r.val]'(by simp [r.isLt]) := by
            refine 𝓏 (fun r hr => ⟨r.val, (𝒜.mp hr).2⟩) ?_ ?_ ?_ ?_
            · intro r hr; simp only [𝒜, 𝒞, true_and]
              exact (𝒜.mp (𝒜.mp hr).1).2.1
            · intro r₁ _ r₂ _ e; have hv := congrArg Fin.val e; exact Fin.ext hv
            · intro r hr
              refine ⟨⟨r.val, by have := r.isLt; omega⟩, ?_, Fin.ext rfl⟩
              simp only [idxL, idxSet, 𝒜, 𝒞, true_and]
              exact ⟨⟨(𝒜.mp hr).2, lt_trans r.isLt hjp⟩, r.isLt⟩
            · intro r hr; dsimp only [L]; rw [𝕿 (by simp [(𝒜.mp hr).2])]
          rw [h1]
          have htake : (p.take (p.length - i)).sum = ∑ t : Fin (p.length - i), p[t.val]'(by have := t.isLt; omega) := by
            have hlen : (p.take (p.length - i)).length = p.length - i := by simp
            rw [← 𝔸 (f := fun t : Fin (p.length - i) => p[t.val]'(by have := t.isLt; omega))]
            congr 1; apply 𝔟 (by simp [hlen]); intro u _ _; simp [𝔯, 𝔕]
          rw [htake]
          refine 𝓏 (fun r hr => ⟨p.length - 1 - r.val, by
            have := (𝒜.mp hr).2; have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒞 _
          · intro r₁ _ r₂ _ e; have hv := congrArg Fin.val e; dsimp only at hv; have := r₁.isLt; have := r₂.isLt; exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨p.length - 1 - t.val, by have := t.isLt; omega⟩, ?_, Fin.ext (by dsimp only; have := t.isLt; omega)⟩
            simp only [𝒜, 𝒞, true_and]; have := t.isLt; omega
          · intro r _; simp only [𝖑]
        have hR_sum : ∑ r ∈ idxR, L[r.val]'(by omega) = (n.take (j - p.length)).sum := by
          have h1 : ∑ r ∈ idxR, L[r.val]'(by omega) =
              ∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => r.val < j - p.length),
                n[r.val]'r.isLt := by
            refine 𝓏 (fun r hr => ⟨r.val - p.length, by
              have := (𝒜.mp hr).2; have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
            · intro r hr; simp only [𝒜, 𝒞, true_and]
              have := (𝒜.mp (𝒜.mp hr).1).2.2
              have := (𝒜.mp hr).2; omega
            · intro r₁ hr₁ r₂ hr₂ e
              have hv := congrArg Fin.val e; dsimp only at hv
              have := (𝒜.mp hr₁).2; have := (𝒜.mp hr₂).2; exact Fin.ext (by omega)
            · intro r hr
              have hlt := (𝒜.mp hr).2
              refine ⟨⟨p.length + r.val, by have := r.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
              simp only [idxR, idxSet, 𝒜, 𝒞, true_and]; omega
            · intro r hr; dsimp only [L]; rw [𝕸 (by simp [(𝒜.mp hr).2])]; simp
          rw [h1]
          have htake : (n.take (j - p.length)).sum = ∑ t : Fin (j - p.length), n[t.val]'(by have := t.isLt; omega) := by
            have hlen : (n.take (j - p.length)).length = j - p.length := by simp; omega
            rw [← 𝔸 (f := fun t : Fin (j - p.length) => n[t.val]'(by have := t.isLt; omega))]
            congr 1; apply 𝔟 (by simp [hlen]); intro u _ _; simp [𝔯, 𝔕]
          rw [htake]
          refine 𝓏 (fun r hr => ⟨r.val, (𝒜.mp hr).2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro _ _; exact 𝒞 _
          · intro r₁ _ r₂ _ e; have hv := congrArg Fin.val e; exact Fin.ext hv
          · intro t _; exact ⟨⟨t.val, by have := t.isLt; omega⟩, by simp [t.isLt], Fin.ext rfl⟩
        have hSZ_eq : S_Z = (p.take (p.length - i)).sum + (n.take (j - p.length)).sum := by
          dsimp only [S_Z]; rw [hpart, 𝓖 hdisj, hL_sum, hR_sum]
        rw [hSZ_eq]
        exact hvalid_pn (p.length - i) (j - p.length) (by omega) (by omega) (by omega) (by omega)
  intro hzero
  have hci := centerInt_of_int_hk hk (n := S_Z) (by have := neg_abs_le S_Z; omega) (by have := le_abs_self S_Z; omega)
  rw [hzero] at hci
  have : centerInt k (0 : ZMod k) = 0 := by simp [centerInt]
  omega

lemma blkOff_zero {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k)) :
    blkOff p_len T 0 = p_len := by simp [blkOff]

lemma blkOff_succ {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k)) (ℓ : Fin (4 * s)) :
    blkOff p_len T (ℓ.val + 1) = blkOff p_len T ℓ.val + (T ℓ).card := by
  unfold blkOff
  have hfilt : (𝒝 : Finset (Fin (4 * s))).filter (fun x => x.val < ℓ.val + 1) =
      insert ℓ ((𝒝 : Finset (Fin (4 * s))).filter (fun x => x.val < ℓ.val)) := by
    ext x; simp only [𝒵, 𝒜, 𝒞, true_and]
    constructor
    · intro hx
      by_cases heq : x = ℓ
      · exact Or.inl heq
      · exact Or.inr (by have := Fin.val_ne_of_ne heq; omega)
    · rintro (rfl | hx) <;> omega
  rw [hfilt, 𝓵 (by simp)]; omega

lemma blkOff_mono {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : blkOff p_len T r₁ ≤ blkOff p_len T r₂ := by
  unfold blkOff
  have hsub : (𝒝 : Finset (Fin (4 * s))).filter (fun x => x.val < r₁) ⊆
      (𝒝 : Finset (Fin (4 * s))).filter (fun x => x.val < r₂) := fun x hx => by
    simp only [𝒜, 𝒞, true_and] at hx ⊢; omega
  have := Ě hsub (f := fun ℓ => (T ℓ).card); omega

lemma blkOff_end {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k)) :
    blkOff p_len T (4 * s) = p_len + ∑ ℓ : Fin (4 * s), (T ℓ).card := by
  unfold blkOff
  have hflt : (𝒝 : Finset (Fin (4 * s))).filter (fun x => x.val < 4 * s) = 𝒝 := by ext x; simp
  rw [hflt]

lemma exists_unique_blk_of_mem {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k))
    {r : ℕ} (hlo : p_len ≤ r) (hhi : r < blkOff p_len T (4 * s)) :
    ∃! ℓ : Fin (4 * s), blkOff p_len T ℓ.val ≤ r ∧ r < blkOff p_len T (ℓ.val + 1) := by
  let S := (𝒱 (4 * s + 1)).filter fun u => blkOff p_len T u ≤ r
  have hS0 : 0 ∈ S := 𝒜.mpr ⟨𝒣.mpr (by omega), by rw [blkOff_zero]; exact hlo⟩
  let u := S.max' ⟨0, hS0⟩
  have huS : u ∈ S := 𝕑 S ⟨0, hS0⟩
  have hu_le : blkOff p_len T u ≤ r := (𝒜.mp huS).2
  have hu_lt : u < 4 * s := by
    have h1 : u ≤ 4 * s := by have := 𝒣.mp (𝒜.mp huS).1; omega
    by_contra hge
    have heq : u = 4 * s := by omega
    rw [heq] at hu_le; omega
  have hu1_gt : r < blkOff p_len T (u + 1) := by
    by_contra hle; push Not at hle
    have := 𝕖 S (u + 1) (𝒜.mpr ⟨𝒣.mpr (by omega), hle⟩); omega
  refine ⟨⟨u, hu_lt⟩, ⟨hu_le, hu1_gt⟩, fun ℓ ⟨h1, h2⟩ => ?_⟩
  by_contra hne
  have hval : ℓ.val ≠ u := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have := blkOff_mono p_len T (show ℓ.val + 1 ≤ u by omega); omega
  · have := blkOff_mono p_len T (show u + 1 ≤ ℓ.val by omega); omega

lemma blkSlice_card {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k))
    (a b : ℕ) (ℓ : Fin (4 * s)) :
    (blkSlice p_len T a b ℓ).card =
      min b (blkOff p_len T (ℓ.val + 1)) - max a (blkOff p_len T ℓ.val) := by
  let lo := max a (blkOff p_len T ℓ.val)
  let hi := min b (blkOff p_len T (ℓ.val + 1))
  have hsucc := blkOff_succ p_len T ℓ
  have hbij : (blkSlice p_len T a b ℓ).card = (ĳ lo hi).card := by
    refine 𝓨 (fun i _ => blkOff p_len T ℓ.val + i.val) ?_ ?_ ?_
    · intro i hi_mem; have := (𝒜.mp hi_mem).2; rw [ă]; dsimp only [lo, hi]; have := i.isLt; omega
    · intro _ _ _ _ e; exact Fin.ext (by omega)
    · intro x hx; rw [ă] at hx; dsimp only [lo, hi] at hx
      refine ⟨⟨x - blkOff p_len T ℓ.val, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [blkSlice, 𝒜, 𝒞, true_and]; omega
  rw [hbij, Nat.card_Ico]

lemma blkSlice_eq_univ {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k))
    {a b : ℕ} (ℓ : Fin (4 * s)) (h1 : a ≤ blkOff p_len T ℓ.val) (h2 : blkOff p_len T (ℓ.val + 1) ≤ b) :
    blkSlice p_len T a b ℓ = 𝒝 := by
  ext i; simp only [blkSlice, 𝒜, 𝒞, true_and, iff_true]
  have := blkOff_succ p_len T ℓ; have := i.isLt; omega

lemma blkSlice_eq_empty {k s : ℕ} (p_len : ℕ) (T : Fin (4 * s) → Finset (ZMod k))
    {a b : ℕ} (ℓ : Fin (4 * s)) (hout : b ≤ blkOff p_len T ℓ.val ∨ blkOff p_len T (ℓ.val + 1) ≤ a) :
    blkSlice p_len T a b ℓ = ∅ := by
  ext i; simp only [blkSlice, 𝒜, 𝒞, true_and, 𝓣, iff_false]
  have := blkOff_succ p_len T ℓ; have := i.isLt; omega

lemma sum_full_T {k s : ℕ} (T : Fin (4 * s) → Finset (ZMod k))
    (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ) (ℓ : Fin (4 * s)) :
    ∑ i : Fin (T ℓ).card, (t ℓ i).val = ∑ x ∈ T ℓ, x := 𝓏 (fun i _ => (t ℓ i).val) (fun i _ => (t ℓ i).2)
    (fun _ _ _ _ e => (t ℓ).injective (Subtype.ext e))
    (fun x hx => ⟨(t ℓ).symm ⟨x, hx⟩, 𝒞 _, by simp⟩) (fun _ _ => rfl)

lemma sum_slice_img {k s : ℕ} (T : Fin (4 * s) → Finset (ZMod k))
    (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ) (ℓ : Fin (4 * s)) (I : Finset (Fin (T ℓ).card)) :
    ∑ i ∈ I, (t ℓ i).val = ∑ x ∈ I.image (fun i => (t ℓ i).val), x := by
  rw [𝓑 (fun _ _ _ _ e => (t ℓ).injective (Subtype.ext e))]

lemma sideP_zero {k : ℕ} (p : List ℤ) {a b : ℕ} (hge : p.length ≤ a) :
    ∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val ∧ r.val < b),
      ((p.reverse[r.val]'(by simp [r.isLt]) : ℤ) : ZMod k) = 0 := by
  have hflt : (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val ∧ r.val < b) = ∅ := by
    ext r; simp only [𝒜, 𝒞, true_and, 𝓣, iff_false]; have := r.isLt; omega
  rw [hflt, 𝒴]

lemma sideP_suf {k : ℕ} (p : List ℤ) {a b : ℕ} (ha : a ≤ p.length) (hb : p.length ≤ b) :
    ∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val ∧ r.val < b),
      ((p.reverse[r.val]'(by simp [r.isLt]) : ℤ) : ZMod k) =
    (((p.take (p.length - a)).sum : ℤ) : ZMod k) := by
  have hflt : (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val ∧ r.val < b) =
      (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val) := by
    ext r; simp only [𝒜, 𝒞, true_and, and_iff_left_iff_imp]; intro _; have := r.isLt; omega
  rw [hflt]; exact sum_filter_rev_suffix p ha

lemma sideN_zero {k : ℕ} (n : List ℤ) {endD a b : ℕ} (hle : b ≤ endD) :
    ∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => a ≤ endD + r.val ∧ endD + r.val < b),
      ((n[r.val]'r.isLt : ℤ) : ZMod k) = 0 := by
  have hflt : (𝒝 : Finset (Fin n.length)).filter (fun r => a ≤ endD + r.val ∧ endD + r.val < b) = ∅ := by
    ext r; simp only [𝒜, 𝒞, true_and, 𝓣, iff_false]; omega
  rw [hflt, 𝒴]

lemma sideN_pre {k : ℕ} (n : List ℤ) {endD a b : ℕ} (ha : a ≤ endD) (hb : endD ≤ b) (hbA : b ≤ endD + n.length) :
    ∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => a ≤ endD + r.val ∧ endD + r.val < b),
      ((n[r.val]'r.isLt : ℤ) : ZMod k) =
    (((n.take (b - endD)).sum : ℤ) : ZMod k) := by
  have hflt : (𝒝 : Finset (Fin n.length)).filter (fun r => a ≤ endD + r.val ∧ endD + r.val < b) =
      (𝒝 : Finset (Fin n.length)).filter (fun r => r.val < b - endD) := by
    ext r; simp only [𝒜, 𝒞, true_and]; omega
  rw [hflt]; exact sum_filter_prefix n (by omega)

lemma build_ordered_equiv {k s : ℕ}
    (A' P N : Finset (ZMod k)) (T : Fin (4 * s) → Finset (ZMod k))
    (hPN_disj : Disjoint P N)
    (hT_pw : Pairwise fun ℓ₁ ℓ₂ => Disjoint (T ℓ₁) (T ℓ₂))
    (hPN_T_disj : Disjoint (P ∪ N) (𝒝.biUnion T))
    (hcov : P ∪ N ∪ 𝒝.biUnion T = A')
    (p n : List ℤ)
    (hp_nd : p.Nodup) (hp_cast : p.toFinset.image (𝕎 : ℤ → ZMod k) = P)
    (hp_inj : 𝔪 (𝕎 : ℤ → ZMod k) (p.toFinset : Set ℤ))
    (hn_nd : n.Nodup) (hn_cast : n.toFinset.image (𝕎 : ℤ → ZMod k) = N)
    (hn_inj : 𝔪 (𝕎 : ℤ → ZMod k) (n.toFinset : Set ℤ))
    (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ) :
    let endD := blkOff p.length T (4 * s)
    endD + n.length = A'.card ∧
    ∃ e : Fin A'.card ≃ {x : ZMod k // x ∈ A'},
      ∀ a b : ℕ, a ≤ b → b ≤ A'.card →
        ∑ r ∈ 𝒝.filter (fun r : Fin A'.card => a ≤ r.val ∧ r.val < b), (e r).val =
          sideSum p n endD a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val := by
  classical
  let endD := blkOff p.length T (4 * s)
  have hplen : p.length = P.card := by
    rw [← hp_cast, 𝓁 hp_inj, 𝒲 hp_nd]
  have hnlen : n.length = N.card := by
    rw [← hn_cast, 𝓁 hn_inj, 𝒲 hn_nd]
  have hT_card : (𝒝.biUnion T).card = ∑ ℓ : Fin (4 * s), (T ℓ).card := 𝕃 fun a _ b _ hne => hT_pw hne
  have hcard_eq : endD + n.length = A'.card := by
    dsimp only [endD]
    rw [blkOff_end, ← hT_card, hplen, hnlen, ← hcov, 𝓪 hPN_T_disj, 𝓪 hPN_disj]; ring
  refine ⟨hcard_eq, ?_⟩
  have hmemA_P : ∀ x ∈ P, x ∈ A' := fun x hx => hcov ▸ 𝒩 _ (𝒩 _ hx)
  have hmemA_N : ∀ x ∈ N, x ∈ A' := fun x hx => hcov ▸ 𝒩 _ (𝒶 _ hx)
  have hmemA_T : ∀ (ℓ : Fin (4 * s)) (x : ZMod k), x ∈ T ℓ → x ∈ A' := fun ℓ x hx =>
    hcov ▸ 𝒶 _ (𝓇.mpr ⟨ℓ, 𝒞 _, hx⟩)
  let f : Fin A'.card → {x : ZMod k // x ∈ A'} := fun r =>
    if hrp : r.val < p.length then
      ⟨((p.reverse[r.val]'(by simp [hrp]) : ℤ) : ZMod k),
        hmemA_P _ (hp_cast ▸ 𝒰 _ (𝒬.mpr (𝓰.mp (𝒽 _))))⟩
    else if hrd : r.val < endD then
      let hEx := exists_unique_blk_of_mem p.length T (by omega) hrd
      let ℓ := Classical.choose hEx
      have hℓ : blkOff p.length T ℓ.val ≤ r.val ∧ r.val < blkOff p.length T (ℓ.val + 1) :=
        (Classical.choose_spec hEx).1
      have hlt : r.val - blkOff p.length T ℓ.val < (T ℓ).card := by
        have hsucc := blkOff_succ p.length T ℓ; omega
      ⟨(t ℓ ⟨r.val - blkOff p.length T ℓ.val, hlt⟩).val, hmemA_T ℓ _ (t ℓ _).2⟩
    else
      ⟨((n[r.val - endD]'(𝕾 (Ć hrd) (lt_of_lt_of_eq r.isLt hcard_eq.symm)) : ℤ) : ZMod k),
        hmemA_N _ (hn_cast ▸ 𝒰 _ (𝒬.mpr (𝒽 _)))⟩
  have hf_val_P : ∀ (r : Fin A'.card) (hrp : r.val < p.length),
      (f r).val = ((p.reverse[r.val]'(by simp [hrp]) : ℤ) : ZMod k) := fun r hrp => by dsimp only [f]; rw [dif_pos hrp]
  have hf_val_T : ∀ (r : Fin A'.card) (ℓ : Fin (4 * s))
      (h1 : blkOff p.length T ℓ.val ≤ r.val) (h2 : r.val < blkOff p.length T (ℓ.val + 1)),
      (f r).val = (t ℓ ⟨r.val - blkOff p.length T ℓ.val, by rw [blkOff_succ] at h2; omega⟩).val := by
    intro r ℓ h1 h2
    have hrp : ¬ (r.val < p.length) := by have := blkOff_mono p.length T (𝔇 ℓ.val); rw [blkOff_zero] at this; omega
    have hrd : r.val < endD := lt_of_lt_of_le h2 (blkOff_mono p.length T (show ℓ.val + 1 ≤ 4 * s by exact ℓ.isLt))
    dsimp only [f]; rw [dif_neg hrp, dif_pos hrd]
    have hEx := exists_unique_blk_of_mem p.length T (by omega) hrd
    have heq : Classical.choose hEx = ℓ := (Classical.choose_spec hEx).2 ℓ ⟨h1, h2⟩ |>.symm
    subst heq; rfl
  have hf_val_N : ∀ (r : Fin A'.card) (hrd : endD ≤ r.val),
      (f r).val = ((n[r.val - endD]'(𝕾 hrd (lt_of_lt_of_eq r.isLt hcard_eq.symm)) : ℤ) : ZMod k) := by
    intro r hrd
    have hpl : p.length ≤ endD := by have := blkOff_mono p.length T (𝔇 (4 * s)); rw [blkOff_zero] at this; exact this
    dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega)]
  have hf_inj : 𝓀 f := by
    intro r₁ r₂ heq
    have hveq : (f r₁).val = (f r₂).val := congrArg Subtype.val heq
    have hmemP : ∀ r : Fin A'.card, r.val < p.length → (f r).val ∈ P := fun r hrp => by
      rw [hf_val_P r hrp]; exact hp_cast ▸ 𝒰 _ (𝒬.mpr (𝓰.mp (𝒽 _)))
    have hmemT : ∀ r : Fin A'.card, p.length ≤ r.val → r.val < endD → (f r).val ∈ 𝒝.biUnion T := fun r h1 h2 => by
      obtain ⟨ℓ, ⟨hl1, hl2⟩, _⟩ := exists_unique_blk_of_mem p.length T h1 h2
      rw [hf_val_T r ℓ hl1 hl2]; exact 𝓇.mpr ⟨ℓ, 𝒞 _, (t ℓ _).2⟩
    have hmemN : ∀ r : Fin A'.card, endD ≤ r.val → (f r).val ∈ N := fun r hrd => by
      rw [hf_val_N r hrd]; exact hn_cast ▸ 𝒰 _ (𝒬.mpr (𝒽 _))
    have hpl : p.length ≤ endD := by have := blkOff_mono p.length T (𝔇 (4 * s)); rw [blkOff_zero] at this; exact this
    by_cases h1p : r₁.val < p.length
    · by_cases h2p : r₂.val < p.length
      · rw [hf_val_P r₁ h1p, hf_val_P r₂ h2p] at hveq
        have hzeq := hp_inj (𝒬.mpr (𝓰.mp (𝒽 _)))
          (𝒬.mpr (𝓰.mp (𝒽 _))) hveq
        exact Fin.ext ((𝓽 (𝖚.mpr hp_nd)).mp hzeq)
      · by_cases h2d : r₂.val < endD
        · exact (𝒢.mp hPN_T_disj (𝒩 _ (hmemP r₁ h1p)) (hveq ▸ hmemT r₂ (by omega) h2d)).elim
        · exact (𝒢.mp hPN_disj (hmemP r₁ h1p) (hveq ▸ hmemN r₂ (by omega))).elim
    · by_cases h1d : r₁.val < endD
      · by_cases h2p : r₂.val < p.length
        · exact (𝒢.mp hPN_T_disj (𝒩 _ (hmemP r₂ h2p)) (hveq.symm ▸ hmemT r₁ (by omega) h1d)).elim
        · by_cases h2d : r₂.val < endD
          · obtain ⟨ℓ₁, ⟨h1a, h1b⟩, _⟩ := exists_unique_blk_of_mem p.length T (by omega) h1d
            obtain ⟨ℓ₂, ⟨h2a, h2b⟩, _⟩ := exists_unique_blk_of_mem p.length T (by omega) h2d
            rw [hf_val_T r₁ ℓ₁ h1a h1b, hf_val_T r₂ ℓ₂ h2a h2b] at hveq
            have hℓeq : ℓ₁ = ℓ₂ := by by_contra hne; exact 𝒢.mp (hT_pw hne) (t ℓ₁ _).2 (hveq ▸ (t ℓ₂ _).2)
            subst hℓeq
            have hiv := congrArg Fin.val ((t ℓ₁).injective (Subtype.ext hveq)); dsimp only at hiv; exact Fin.ext (by omega)
          · exact (𝒢.mp hPN_T_disj (𝒶 _ (hmemN r₂ (by omega))) (hveq.symm ▸ hmemT r₁ (by omega) h1d)).elim
      · by_cases h2p : r₂.val < p.length
        · exact (𝒢.mp hPN_disj (hmemP r₂ h2p) (hveq.symm ▸ hmemN r₁ (by omega))).elim
        · by_cases h2d : r₂.val < endD
          · exact (𝒢.mp hPN_T_disj (𝒶 _ (hmemN r₁ (by omega))) (hveq ▸ hmemT r₂ (by omega) h2d)).elim
          · rw [hf_val_N r₁ (by omega), hf_val_N r₂ (by omega)] at hveq
            have hzeq := hn_inj (𝒬.mpr (𝒽 _)) (𝒬.mpr (𝒽 _)) hveq
            have hsub := (𝓽 hn_nd).mp hzeq; exact Fin.ext (by omega)
  let e : Fin A'.card ≃ {x : ZMod k // x ∈ A'} :=
    Equiv.ofBijective f ((𝓃 f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨e, fun a b _hab _hbA => ?_⟩
  let I := (𝒝 : Finset (Fin A'.card)).filter fun r => a ≤ r.val ∧ r.val < b
  let I_P := I.filter fun r => r.val < p.length
  let I_D := I.filter fun r => p.length ≤ r.val ∧ r.val < endD
  let I_N := I.filter fun r => endD ≤ r.val
  have hpl : p.length ≤ endD := by have := blkOff_mono p.length T (𝔇 (4 * s)); rw [blkOff_zero] at this; exact this
  have hpart3 : I = I_P ∪ I_D ∪ I_N := by
    ext r; simp only [I_P, I_D, I_N, 𝒸, 𝒜]
    constructor
    · intro hr
      by_cases h1 : r.val < p.length
      · exact Or.inl (Or.inl ⟨hr, h1⟩)
      · by_cases h2 : r.val < endD
        · exact Or.inl (Or.inr ⟨hr, by omega, h2⟩)
        · exact Or.inr ⟨hr, by omega⟩
    · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
  have hd_PD : Disjoint I_P I_D := by rw [𝓘]; intro r _ h1 h2; omega
  have hd_PN : Disjoint (I_P ∪ I_D) I_N := by
    rw [𝕆]; constructor <;> (rw [𝓘]; intro r _ h1 h2; omega)
  have hsum_P : ∑ r ∈ I_P, (e r).val =
      ∑ r ∈ (𝒝 : Finset (Fin p.length)).filter (fun r => a ≤ r.val ∧ r.val < b),
        ((p.reverse[r.val]'(by simp [r.isLt]) : ℤ) : ZMod k) := by
    refine 𝓏 (fun r hr => ⟨r.val, (𝒜.mp hr).2⟩) ?_ ?_ ?_ ?_
    · intro r hr; simp only [𝒜, 𝒞, true_and]; exact (𝒜.mp (𝒜.mp hr).1).2
    · intro r₁ _ r₂ _ e; have hv := congrArg Fin.val e; exact Fin.ext hv
    · intro r hr; refine ⟨⟨r.val, by have := r.isLt; omega⟩, ?_, Fin.ext rfl⟩
      simp only [I_P, I, 𝒜, 𝒞, true_and]; exact ⟨(𝒜.mp hr).2, r.isLt⟩
    · intro r hr; exact hf_val_P r (𝒜.mp hr).2
  have hsum_N : ∑ r ∈ I_N, (e r).val =
      ∑ r ∈ (𝒝 : Finset (Fin n.length)).filter (fun r => a ≤ endD + r.val ∧ endD + r.val < b),
        ((n[r.val]'r.isLt : ℤ) : ZMod k) := by
    refine 𝓏 (fun r hr => ⟨r.val - endD, by have := (𝒜.mp hr).2; have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro r hr; have := (𝒜.mp hr).2; have := (𝒜.mp (𝒜.mp hr).1).2
      simp only [𝒜, 𝒞, true_and]; omega
    · intro r₁ hr₁ r₂ hr₂ e; have hv := congrArg Fin.val e; dsimp only at hv
      have := (𝒜.mp hr₁).2; have := (𝒜.mp hr₂).2; exact Fin.ext (by omega)
    · intro r hr; have := (𝒜.mp hr).2
      refine ⟨⟨endD + r.val, by have := r.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [I_N, I, 𝒜, 𝒞, true_and]; omega
    · intro r hr; exact hf_val_N r (𝒜.mp hr).2
  have hsum_D : ∑ r ∈ I_D, (e r).val =
      ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val := by
    let I_blk (ℓ : Fin (4 * s)) : Finset (Fin A'.card) :=
      I_D.filter fun r => blkOff p.length T ℓ.val ≤ r.val ∧ r.val < blkOff p.length T (ℓ.val + 1)
    have hID_un : I_D = (𝒝 : Finset (Fin (4 * s))).biUnion I_blk := by
      ext r; simp only [I_blk, 𝓇, 𝒞, true_and, 𝒜]
      constructor
      · intro hr; obtain ⟨ℓ, hℓ, _⟩ := exists_unique_blk_of_mem p.length T (𝒜.mp hr).2.1 (𝒜.mp hr).2.2
        exact ⟨ℓ, hr, hℓ⟩
      · rintro ⟨_, hr, _⟩; exact hr
    have hID_pw : 𝔾 ((𝒝 : Finset (Fin (4 * s))) : Set (Fin (4 * s))) I_blk := by
      intro ℓ₁ _ ℓ₂ _ hne; change Disjoint (I_blk ℓ₁) (I_blk ℓ₂); dsimp only [I_blk]; rw [𝓘]; intro r _ h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := blkOff_mono p.length T (show ℓ₁.val + 1 ≤ ℓ₂.val by omega); omega
      · have := blkOff_mono p.length T (show ℓ₂.val + 1 ≤ ℓ₁.val by omega); omega
    rw [hID_un, 𝕞 hID_pw]
    refine 𝒼 rfl fun ℓ _ => ?_
    refine 𝓏 (fun r hr => ⟨r.val - blkOff p.length T ℓ.val, by
        have h12 := (𝒜.mp hr).2; rw [blkOff_succ] at h12; omega⟩) ?_ ?_ ?_ ?_
    · intro r hr; have h12 := (𝒜.mp hr).2
      have hab' := (𝒜.mp (𝒜.mp (𝒜.mp hr).1).1).2
      simp only [blkSlice, 𝒜, 𝒞, true_and]; omega
    · intro r₁ hr₁ r₂ hr₂ e; have hv := congrArg Fin.val e; dsimp only at hv
      have := (𝒜.mp hr₁).2.1; have := (𝒜.mp hr₂).2.1; exact Fin.ext (by omega)
    · intro i hi; have hab' := (𝒜.mp hi).2
      have hhi_ℓ : blkOff p.length T ℓ.val + i.val < blkOff p.length T (ℓ.val + 1) := by rw [blkOff_succ]; have := i.isLt; omega
      have hhi_D : blkOff p.length T ℓ.val + i.val < endD :=
        lt_of_lt_of_le hhi_ℓ (blkOff_mono p.length T (show ℓ.val + 1 ≤ 4 * s by exact ℓ.isLt))
      have hlo_P : p.length ≤ blkOff p.length T ℓ.val + i.val := by
        have := blkOff_mono p.length T (𝔇 ℓ.val); rw [blkOff_zero] at this; omega
      refine ⟨⟨blkOff p.length T ℓ.val + i.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [I_blk, I_D, I, 𝒜, 𝒞, true_and]; exact ⟨⟨hab', hlo_P, hhi_D⟩, by omega, hhi_ℓ⟩
    · intro r hr; exact hf_val_T r ℓ (𝒜.mp hr).2.1 (𝒜.mp hr).2.2
  change ∑ r ∈ I, (e r).val = _
  rw [hpart3, 𝓖 hd_PN, 𝓖 hd_PD, hsum_P, hsum_D, hsum_N]
  dsimp only [sideSum]; abel

lemma take_bounds_p {k : ℕ} (hk : 2 ≤ k) (p : List ℤ)
    (hp_pos : ∀ z ∈ p, 0 < z) (hp_sum_lt : 100 * p.sum < (k : ℤ)) {u : ℕ} (_hu : u ≤ p.length) :
    0 ≤ (p.take u).sum ∧ 100 * (p.take u).sum < (k : ℤ) ∧ centerInt k (((p.take u).sum : ℤ) : ZMod k) = (p.take u).sum := by
  have hsp : p.sum = (p.take u).sum + (p.drop u).sum := by
    conv_lhs => rw [← 𝔎 u p]; exact 𝓯
  have h1 : 0 ≤ (p.take u).sum := 𝕓 fun z hz => le_of_lt (hp_pos z (𝖏 hz))
  have h2 : 0 ≤ (p.drop u).sum := 𝕓 fun z hz => le_of_lt (hp_pos z (𝖐 hz))
  exact ⟨h1, by omega, centerInt_of_int_hk hk (by omega) (by omega)⟩

lemma take_bounds_n {k : ℕ} (hk : 2 ≤ k) (n : List ℤ)
    (hn_neg : ∀ z ∈ n, z < 0) (hn_sum_lt : 100 * (-n.sum) < (k : ℤ)) {v : ℕ} (_hv : v ≤ n.length) :
    (n.take v).sum ≤ 0 ∧ 100 * (-(n.take v).sum) < (k : ℤ) ∧ centerInt k (((n.take v).sum : ℤ) : ZMod k) = (n.take v).sum := by
  have hsp : n.sum = (n.take v).sum + (n.drop v).sum := by
    conv_lhs => rw [← 𝔎 v n]; exact 𝓯
  have hneg_le : ∀ l : List ℤ, (∀ z ∈ l, z < 0) → l.sum ≤ 0 := fun l => by
    induction l with
    | nil => intro _; simp
    | cons x xs ih => intro h; simp only [𝔜]; have := h x (by simp); have := ih fun w hw => h w (by simp [hw]); omega
  have h1 : (n.take v).sum ≤ 0 := hneg_le _ fun z hz => hn_neg z (𝖏 hz)
  have h2 : (n.drop v).sum ≤ 0 := hneg_le _ fun z hz => hn_neg z (𝖐 hz)
  exact ⟨h1, by omega, centerInt_of_int_hk hk (by omega) (by omega)⟩

lemma caseA_Sfull_empty {k K s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s)
    (D : Fin s → Finset (ZMod k)) (T : Fin (4 * s) → Finset (ZMod k))
    (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ)
    (p n : List ℤ) (endD : ℕ) (hendD : endD = blkOff p.length T (4 * s))
    (hD_diss : ∀ j : Fin s, IsDissociated (D j))
    (hT_sub_D : ∀ ℓ : Fin (4 * s), T ℓ ⊆ D (blkIdx ℓ))
    (hT_pw : Pairwise fun ℓ₁ ℓ₂ => Disjoint (T ℓ₁) (T ℓ₂))
    (h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card)
    (hp_pos : ∀ z ∈ p, 0 < z) (hn_neg : ∀ z ∈ n, z < 0)
    (hp_sum_lt : 100 * p.sum < (k : ℤ)) (hn_sum_lt : 100 * (-n.sum) < (k : ℤ))
    (IS_p IS_n : Finset ℤ)
    (hISp_mem : ∀ u ≤ p.length, (p.take u).sum ∈ IS_p)
    (hISn_mem : ∀ v ≤ n.length, (n.take v).sum ∈ IS_n)
    (hAcc0_p : ∀ r : Fin K, centerInt k (-(∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨0, by omega⟩).card =>
        i.val < r.val + 1), (t ⟨0, by omega⟩ i).val)) ∉ IS_p)
    (hAccLast_n : ∀ r : Fin K, centerInt k (-(∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
        (T ⟨4 * s - 1, by omega⟩).card - (r.val + 1) ≤ i.val), (t ⟨4 * s - 1, by omega⟩ i).val)) ∉ IS_n)
    (hPermPair : ∀ r : Fin (2 * s - 1), ∀ u v : ℕ, 1 ≤ u → u ≤ K → 1 ≤ v → v ≤ K →
      (∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨2 * r.val + 1, by omega⟩).card =>
        (T ⟨2 * r.val + 1, by omega⟩).card - u ≤ i.val), (t ⟨2 * r.val + 1, by omega⟩ i).val) +
      (∑ j ∈ 𝒝.filter (fun j : Fin (T ⟨2 * r.val + 2, by omega⟩).card =>
        j.val < v), (t ⟨2 * r.val + 2, by omega⟩ j).val) ≠ 0)
    {a b : ℕ} (hab : a < b) (hbA : b ≤ endD + n.length)
    (hall_small : ∀ ℓ : Fin (4 * s), (blkSlice p.length T a b ℓ).card < K) :
    sideSum p n endD a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val ≠ 0 := by
  subst hendD
  have : NeZero k := ⟨by omega⟩
  have hno_full : ∀ ℓ : Fin (4 * s), ¬(a ≤ blkOff p.length T ℓ.val ∧ blkOff p.length T (ℓ.val + 1) ≤ b) := by
    intro ℓ ⟨h1, h2⟩
    have heq := blkSlice_eq_univ p.length T ℓ h1 h2
    have hlt := hall_small ℓ; rw [heq, 𝓊, 𝓉] at hlt
    have := h2K_lt_T ℓ; omega
  have hp_lt_endD : p.length < blkOff p.length T (4 * s) := by
    have h0 := blkOff_zero p.length T; have h1 := blkOff_succ p.length T ⟨0, by omega⟩
    dsimp only at h1; rw [zero_add] at h1
    have h2 := blkOff_mono p.length T (show 1 ≤ 4 * s by omega); have := h2K_lt_T ⟨0, by omega⟩; omega
  by_cases hbp : b ≤ p.length
  · have hD0 : ∀ ℓ : Fin (4 * s), blkSlice p.length T a b ℓ = ∅ := fun ℓ =>
      blkSlice_eq_empty p.length T ℓ (Or.inl (by have := blkOff_mono p.length T (𝔇 ℓ.val); rw [blkOff_zero] at this; omega))
    simp only [hD0, 𝒴, 𝖄, add_zero]
    rw [sideSum, sideN_zero n (by omega), add_zero]
    let idxP := (𝒝 : Finset (Fin p.length)).filter fun r => a ≤ r.val ∧ r.val < b
    let S_Z : ℤ := ∑ r ∈ idxP, p.reverse[r.val]'(by simp [r.isLt])
    have hcast : ∑ r ∈ idxP, ((p.reverse[r.val]'(by simp [r.isLt]) : ℤ) : ZMod k) = (S_Z : ZMod k) := by simp [S_Z]
    rw [hcast]
    have hSZ_pos : 0 < S_Z := 𝕲 (fun r _ => hp_pos _ (𝓰.mp (𝒽 _)))
      ⟨⟨a, by omega⟩, by simp [idxP, hab]⟩
    have hSZ_le : S_Z ≤ p.sum := by
      have hp_rev : p.sum = ∑ r : Fin p.length, p.reverse[r.val]'(by simp [r.isLt]) := by
        rw [← ŀ, ← 𝔸 (f := fun r : Fin p.length => p.reverse[r.val]'(by simp [r.isLt]))]
        congr 1; apply 𝔟 (by simp); intro u _ _; simp [𝔯]
      rw [hp_rev]; exact 𝕤 fun r => le_of_lt (hp_pos _ (𝓰.mp (𝒽 _)))
    intro h0; have hci := centerInt_of_int_hk hk (n := S_Z) (by omega) (by omega)
    rw [h0] at hci
    have : centerInt k (0 : ZMod k) = 0 := by simp [centerInt]
    omega
  · by_cases haD : blkOff p.length T (4 * s) ≤ a
    · have hD0 : ∀ ℓ : Fin (4 * s), blkSlice p.length T a b ℓ = ∅ := fun ℓ =>
        blkSlice_eq_empty p.length T ℓ (Or.inr (by have := blkOff_mono p.length T (show ℓ.val + 1 ≤ 4 * s by exact ℓ.isLt); omega))
      simp only [hD0, 𝒴, 𝖄, add_zero]
      rw [sideSum, sideP_zero p (by omega), zero_add]
      let idxN := (𝒝 : Finset (Fin n.length)).filter fun r => a ≤ blkOff p.length T (4 * s) + r.val ∧ blkOff p.length T (4 * s) + r.val < b
      let S_Z : ℤ := ∑ r ∈ idxN, n[r.val]'r.isLt
      have hcast : ∑ r ∈ idxN, ((n[r.val]'r.isLt : ℤ) : ZMod k) = (S_Z : ZMod k) := by simp [S_Z]
      rw [hcast]
      have hSZ_neg : S_Z < 0 := 𝕳 (fun r _ => hn_neg _ (𝒽 _))
        ⟨⟨a - blkOff p.length T (4 * s), by omega⟩, by simp only [idxN, 𝒜, 𝒞, true_and]; omega⟩
      have hSZ_ge : n.sum ≤ S_Z := by
        have hn_all : n.sum = ∑ r : Fin n.length, n[r.val]'r.isLt := by
          rw [← 𝔸 (f := fun r : Fin n.length => n[r.val]'r.isLt)]
          congr 1; apply 𝔟 (by simp); intro u _ _; simp
        rw [hn_all]
        have hcomp := 𝔅 idxN (fun r : Fin n.length => n[r.val]'r.isLt)
        have hcompl_le : ∑ r ∈ idxNᶜ, n[r.val]'r.isLt ≤ 0 := ę fun r _ => le_of_lt (hn_neg _ (𝒽 _))
        dsimp only [S_Z]; omega
      intro h0; have hci := centerInt_of_int_hk hk (n := S_Z) (by omega) (by omega)
      rw [h0] at hci
      have : centerInt k (0 : ZMod k) = 0 := by simp [centerInt]
      omega
    · push Not at hbp haD
      by_cases hap : a < p.length
      ·
        have hb1 : b < blkOff p.length T 1 := by
          by_contra hge; push Not at hge
          exact hno_full ⟨0, by omega⟩ ⟨by rw [blkOff_zero]; omega, hge⟩
        have hb_le_endD : b ≤ blkOff p.length T (4 * s) := by have := blkOff_mono p.length T (show 1 ≤ 4 * s by omega); omega
        have hsumD : ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val =
            ∑ i ∈ blkSlice p.length T a b ⟨0, by omega⟩, (t ⟨0, by omega⟩ i).val := by
          rw [𝔞 ⟨0, by omega⟩]
          · intro ℓ _ hne
            have hge1 : 1 ≤ ℓ.val := by have := Fin.val_ne_of_ne hne; dsimp only at this; omega
            rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_of_lt (lt_of_lt_of_le hb1 (blkOff_mono p.length T hge1)))), 𝒴]
          · intro h; exact (h (𝒞 _)).elim
        have hcard0 : (blkSlice p.length T a b ⟨0, by omega⟩).card = b - p.length := by
          rw [blkSlice_card, blkOff_zero, min_eq_left (le_of_lt hb1), max_eq_right (le_of_lt hap)]
        have hr_lt : b - p.length - 1 < K := by have := hall_small ⟨0, by omega⟩; omega
        have hslice0 : blkSlice p.length T a b ⟨0, by omega⟩ =
            𝒝.filter fun i : Fin (T ⟨0, by omega⟩).card => i.val < (b - p.length - 1) + 1 := by
          ext i; simp only [blkSlice, blkOff_zero, 𝒜, 𝒞, true_and]; omega
        rw [hsumD, hslice0, sideSum, sideP_suf p (le_of_lt hap) (le_of_lt hbp), sideN_zero n hb_le_endD, add_zero]
        intro h0
        have hneg : -(∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨0, by omega⟩).card =>
            i.val < (b - p.length - 1) + 1), (t ⟨0, by omega⟩ i).val) =
            (((p.take (p.length - a)).sum : ℤ) : ZMod k) :=
          neg_eq_iff_add_eq_zero.mpr (by rw [← h0]; abel)
        have hci_eq := (take_bounds_p hk p hp_pos hp_sum_lt (show p.length - a ≤ p.length by omega)).2.2
        exact hAcc0_p ⟨b - p.length - 1, hr_lt⟩ (by rw [hneg, hci_eq]; exact hISp_mem _ (by omega))
      · by_cases hbD : blkOff p.length T (4 * s) < b
        ·
          have ha_last : blkOff p.length T (4 * s - 1) < a := by
            by_contra hle; push Not at hle
            have heq : (4 * s - 1) + 1 = 4 * s := by omega
            exact hno_full ⟨4 * s - 1, by omega⟩ ⟨hle, by dsimp only; rw [heq]; omega⟩
          have hsumD : ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val =
              ∑ i ∈ blkSlice p.length T a b ⟨4 * s - 1, by omega⟩, (t ⟨4 * s - 1, by omega⟩ i).val := by
            rw [𝔞 ⟨4 * s - 1, by omega⟩]
            · intro ℓ _ hne
              have hle : ℓ.val + 1 ≤ 4 * s - 1 := by have := Fin.val_ne_of_ne hne; dsimp only at this; have := ℓ.isLt; omega
              rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_of_lt (lt_of_le_of_lt (blkOff_mono p.length T hle) ha_last))), 𝒴]
            · intro h; exact (h (𝒞 _)).elim
          have hsucc_l : blkOff p.length T (4 * s - 1) + (T ⟨4 * s - 1, by omega⟩).card = blkOff p.length T (4 * s) := by
            have h1 := blkOff_succ p.length T ⟨4 * s - 1, by omega⟩; have heq : (4 * s - 1) + 1 = 4 * s := by omega
            dsimp only at h1; rw [heq] at h1; exact h1.symm
          have hcardl : (blkSlice p.length T a b ⟨4 * s - 1, by omega⟩).card = blkOff p.length T (4 * s) - a := by
            rw [blkSlice_card]; have heq : (4 * s - 1) + 1 = 4 * s := by omega
            dsimp only; rw [heq, min_eq_right (le_of_lt hbD), max_eq_left (le_of_lt ha_last)]
          have hr_lt : blkOff p.length T (4 * s) - a - 1 < K := by have := hall_small ⟨4 * s - 1, by omega⟩; omega
          have hslicel : blkSlice p.length T a b ⟨4 * s - 1, by omega⟩ =
              𝒝.filter fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
                (T ⟨4 * s - 1, by omega⟩).card - ((blkOff p.length T (4 * s) - a - 1) + 1) ≤ i.val := by
            ext i; simp only [blkSlice, 𝒜, 𝒞, true_and]; have := i.isLt; omega
          rw [hsumD, hslicel, sideSum, sideP_zero p (by omega), zero_add, sideN_pre n (le_of_lt haD) (le_of_lt hbD) hbA]
          intro h0
          have hneg : -(∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
              (T ⟨4 * s - 1, by omega⟩).card - ((blkOff p.length T (4 * s) - a - 1) + 1) ≤ i.val), (t ⟨4 * s - 1, by omega⟩ i).val) =
              (((n.take (b - blkOff p.length T (4 * s))).sum : ℤ) : ZMod k) :=
            neg_eq_iff_add_eq_zero.mpr (by rw [← h0]; abel)
          have hci_eq := (take_bounds_n hk n hn_neg hn_sum_lt (show b - blkOff p.length T (4 * s) ≤ n.length by omega)).2.2
          exact hAccLast_n ⟨blkOff p.length T (4 * s) - a - 1, hr_lt⟩ (by rw [hneg, hci_eq]; exact hISn_mem _ (by omega))
        ·
          push Not at hap hbD
          simp only [sideSum, sideP_zero p hap, sideN_zero n hbD, add_zero, zero_add]
          obtain ⟨ℓ₁, ⟨h1a, h1b⟩, _⟩ := exists_unique_blk_of_mem p.length T (r := a) hap haD
          obtain ⟨ℓ₂, ⟨h2a, h2b⟩, _⟩ := exists_unique_blk_of_mem p.length T (r := b - 1) (by omega) (by omega)
          have hℓ12 : ℓ₁.val ≤ ℓ₂.val := by
            by_contra hgt; push Not at hgt; have := blkOff_mono p.length T (show ℓ₂.val + 1 ≤ ℓ₁.val by omega); omega
          have hℓ_gap : ℓ₂.val ≤ ℓ₁.val + 1 := by
            by_contra hgt; push Not at hgt
            let ℓm : Fin (4 * s) := ⟨ℓ₁.val + 1, by have := ℓ₂.isLt; omega⟩
            exact hno_full ℓm ⟨le_of_lt h1b, by have := blkOff_mono p.length T (show ℓm.val + 1 ≤ ℓ₂.val by dsimp only [ℓm]; omega); omega⟩
          by_cases heq12 : ℓ₁ = ℓ₂
          · subst heq12
            rw [𝔞 ℓ₁ (fun ℓ _ hne => by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_trans (blkOff_mono p.length T (by omega)) h1a)), 𝒴]
              · rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_trans (show b ≤ blkOff p.length T (ℓ₁.val + 1) by omega)
                  (blkOff_mono p.length T (by omega)))), 𝒴]) (fun h => (h (𝒞 _)).elim)]
            rw [sum_slice_img]
            apply (hD_diss (blkIdx ℓ₁)).subsetSum_ne_zero
            · intro x hx; rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact hT_sub_D ℓ₁ (t ℓ₁ i).2
            · exact ((𝓗.mp (by rw [blkSlice_card]; omega)).image _)
          · have hℓ2_eq : ℓ₂.val = ℓ₁.val + 1 := by have := Fin.val_ne_of_ne heq12; omega
            have hsum2 : ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val =
                (∑ i ∈ blkSlice p.length T a b ℓ₁, (t ℓ₁ i).val) + (∑ i ∈ blkSlice p.length T a b ℓ₂, (t ℓ₂ i).val) := by
              rw [← 𝓴 (𝓭 ({ℓ₁, ℓ₂} : Finset (Fin (4 * s)))) (fun ℓ _ hnot => by
                simp only [𝒵, 𝓩, not_or] at hnot
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hnot.1) with hlt | hgt
                · rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_trans (blkOff_mono p.length T (by omega)) h1a)), 𝒴]
                · have hv2 := Fin.val_ne_of_ne hnot.2
                  rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_trans (show b ≤ blkOff p.length T (ℓ₂.val + 1) by omega)
                    (blkOff_mono p.length T (by omega)))), 𝒴])]
              exact 𝕐 heq12
            rw [hsum2]
            by_cases hpar : ℓ₁.val % 2 = 0
            · have hblk_eq : blkIdx ℓ₁ = blkIdx ℓ₂ := by
                unfold blkIdx; split_ifs with h1 h2 <;> (try omega) <;> exact Fin.ext (by dsimp only; omega)
              rw [sum_slice_img, sum_slice_img]
              let S1 := (blkSlice p.length T a b ℓ₁).image fun i => (t ℓ₁ i).val
              let S2 := (blkSlice p.length T a b ℓ₂).image fun i => (t ℓ₂ i).val
              have hdisj12 : Disjoint S1 S2 := 𝒹
                (fun x hx => by rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact (t ℓ₁ i).2)
                (𝓋
                  (fun x hx => by rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact (t ℓ₂ i).2) (hT_pw heq12))
              rw [← 𝓖 hdisj12]
              apply (hD_diss (blkIdx ℓ₁)).subsetSum_ne_zero
              · intro x hx; rcases 𝒸.mp hx with h | h
                · rcases 𝒠.mp h with ⟨i, _, rfl⟩; exact hT_sub_D ℓ₁ (t ℓ₁ i).2
                · rcases 𝒠.mp h with ⟨i, _, rfl⟩; rw [hblk_eq]; exact hT_sub_D ℓ₂ (t ℓ₂ i).2
              · exact ((𝓗.mp (by rw [blkSlice_card]; omega)).image _).mono 𝒻
            · let r : Fin (2 * s - 1) := ⟨ℓ₁.val / 2, by have := ℓ₂.isLt; omega⟩
              have hℓ1_fin : ℓ₁ = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
              have hℓ2_fin : ℓ₂ = ⟨2 * r.val + 2, by omega⟩ := Fin.ext (by dsimp only [r]; omega)
              let u := blkOff p.length T (ℓ₁.val + 1) - a
              let v := b - blkOff p.length T ℓ₂.val
              have h2a' : blkOff p.length T (ℓ₁.val + 1) ≤ b - 1 := hℓ2_eq ▸ h2a
              have h1b' : a < blkOff p.length T ℓ₂.val := hℓ2_eq.symm ▸ h1b
              have hcard1 : (blkSlice p.length T a b ℓ₁).card = u := by
                rw [blkSlice_card, min_eq_right (by omega), max_eq_left h1a]
              have hcard2 : (blkSlice p.length T a b ℓ₂).card = v := by
                rw [blkSlice_card, min_eq_left (by omega), max_eq_right (le_of_lt h1b')]
              have hsl1 : blkSlice p.length T a b ℓ₁ = 𝒝.filter fun i : Fin (T ℓ₁).card => (T ℓ₁).card - u ≤ i.val := by
                ext i; simp only [blkSlice, 𝒜, 𝒞, true_and]
                have := blkOff_succ p.length T ℓ₁; have := i.isLt; dsimp only [u]; omega
              have hsl2 : blkSlice p.length T a b ℓ₂ = 𝒝.filter fun j : Fin (T ℓ₂).card => j.val < v := by
                ext j; simp only [blkSlice, 𝒜, 𝒞, true_and]
                have := blkOff_succ p.length T ℓ₂; have := j.isLt; dsimp only [v]; omega
              have huK : u ≤ K := by have := hall_small ℓ₁; omega
              have hvK : v ≤ K := by have := hall_small ℓ₂; omega
              have hsum1 : ∀ ℓ' : Fin (4 * s), ℓ₁ = ℓ' →
                  ∑ i ∈ blkSlice p.length T a b ℓ₁, (t ℓ₁ i).val =
                  ∑ i ∈ 𝒝.filter (fun i : Fin (T ℓ').card => (T ℓ').card - u ≤ i.val), (t ℓ' i).val := by
                intro ℓ' heq; subst heq; rw [hsl1]
              have hsum2' : ∀ ℓ' : Fin (4 * s), ℓ₂ = ℓ' →
                  ∑ j ∈ blkSlice p.length T a b ℓ₂, (t ℓ₂ j).val =
                  ∑ j ∈ 𝒝.filter (fun j : Fin (T ℓ').card => j.val < v), (t ℓ' j).val := by
                intro ℓ' heq; subst heq; rw [hsl2]
              rw [hsum1 _ hℓ1_fin, hsum2' _ hℓ2_fin]
              exact hPermPair r u v (by dsimp only [u]; omega) huK (by dsimp only [v]; omega) hvK

lemma caseB_Sfull_univ {k K s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s)
    (D : Fin s → Finset (ZMod k)) (T : Fin (4 * s) → Finset (ZMod k))
    (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ)
    (p n : List ℤ) (endD : ℕ) (hendD : endD = blkOff p.length T (4 * s))
    (hT_sub_D : ∀ ℓ : Fin (4 * s), T ℓ ⊆ D (blkIdx ℓ))
    (h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card)
    (hD0_disj_Dl : Disjoint (D ⟨0, by omega⟩) (D ⟨s - 1, by omega⟩))
    (δ : ZMod k) (hδ_sum : δ = ∑ ℓ : Fin (4 * s), ∑ x ∈ T ℓ, x)
    (hδ_not_fl : δ ∉ D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩)
    (hδ_diss_fl : IsDissociated (insert δ (D ⟨0, by omega⟩ ∪ D ⟨s - 1, by omega⟩)))
    (hp_pos : ∀ z ∈ p, 0 < z) (hn_neg : ∀ z ∈ n, z < 0)
    (hp_sum_lt : 100 * p.sum < (k : ℤ)) (hn_sum_lt : 100 * (-n.sum) < (k : ℤ))
    (hδ_pos : 0 < centerInt k δ) (hδ_lt : 16 * centerInt k δ < (k : ℤ))
    (hvalid_pn : ∀ u v : ℕ, u ≤ p.length → v ≤ n.length → (u ≠ p.length ∨ v ≠ n.length) →
      (p.take u).sum + centerInt k δ + (n.take v).sum ≠ 0)
    (IS_p IS_n : Finset ℤ)
    (hISp_mem : ∀ u ≤ p.length, (p.take u).sum ∈ IS_p)
    (hISn_mem : ∀ v ≤ n.length, (n.take v).sum ∈ IS_n)
    (hAcc0_n : ∀ r : Fin K, centerInt k ((∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨0, by omega⟩).card =>
        i.val < r.val + 1), (t ⟨0, by omega⟩ i).val) - δ) ∉ IS_n)
    (hAccLast_p : ∀ r : Fin K, centerInt k ((∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
        (T ⟨4 * s - 1, by omega⟩).card - (r.val + 1) ≤ i.val), (t ⟨4 * s - 1, by omega⟩ i).val) - δ) ∉ IS_p)
    {a b : ℕ} (hbA : b ≤ endD + n.length) (hprop : ¬(a = 0 ∧ b = endD + n.length))
    (h0_full : (T ⟨0, by omega⟩).card - K < (blkSlice p.length T a b ⟨0, by omega⟩).card)
    (hl_full : (T ⟨4 * s - 1, by omega⟩).card - K < (blkSlice p.length T a b ⟨4 * s - 1, by omega⟩).card) :
    sideSum p n endD a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val ≠ 0 := by
  subst hendD
  have : NeZero k := ⟨by omega⟩
  have h0_succ := blkOff_succ p.length T ⟨0, by omega⟩
  have hl_succ := blkOff_succ p.length T ⟨4 * s - 1, by omega⟩
  have heq_last : (4 * s - 1) + 1 = 4 * s := by omega
  dsimp only at h0_succ hl_succ; rw [blkOff_zero, zero_add] at h0_succ; rw [heq_last] at hl_succ
  have ha_small : a < p.length + K := by
    rw [blkSlice_card, blkOff_zero] at h0_full; dsimp only at h0_full; rw [zero_add] at h0_full; omega
  have hb_big : blkOff p.length T (4 * s) - K < b := by
    rw [blkSlice_card] at hl_full; dsimp only at hl_full; rw [heq_last] at hl_full; omega
  have hT0 := h2K_lt_T ⟨0, by omega⟩
  have hTl := h2K_lt_T ⟨4 * s - 1, by omega⟩
  have h1_le_last := blkOff_mono p.length T (show 1 ≤ 4 * s - 1 by omega)
  have hp_lt_endD : p.length < blkOff p.length T (4 * s) := by omega
  have hmid_full : ∀ ℓ : Fin (4 * s), 0 < ℓ.val → ℓ.val < 4 * s - 1 → blkSlice p.length T a b ℓ = 𝒝 := by
    intro ℓ hlo hhi
    have h1 := blkOff_mono p.length T (show 1 ≤ ℓ.val by omega)
    have h2 := blkOff_mono p.length T (show ℓ.val + 1 ≤ 4 * s - 1 by omega)
    exact blkSlice_eq_univ p.length T ℓ (by omega) (by omega)
  have h0_ne_l : (⟨0, by omega⟩ : Fin (4 * s)) ≠ ⟨4 * s - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hsumD_decomp : ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val =
      δ - (∑ i ∈ (blkSlice p.length T a b ⟨0, by omega⟩)ᶜ, (t ⟨0, by omega⟩ i).val) -
          (∑ i ∈ (blkSlice p.length T a b ⟨4 * s - 1, by omega⟩)ᶜ, (t ⟨4 * s - 1, by omega⟩ i).val) := by
    have hδ_t : δ = ∑ ℓ : Fin (4 * s), ∑ i : Fin (T ℓ).card, (t ℓ i).val := by
      rw [hδ_sum]; exact 𝒼 rfl fun ℓ _ => (sum_full_T T t ℓ).symm
    have hpair : (∑ i ∈ (blkSlice p.length T a b ⟨0, by omega⟩)ᶜ, (t ⟨0, by omega⟩ i).val) +
        (∑ i ∈ (blkSlice p.length T a b ⟨4 * s - 1, by omega⟩)ᶜ, (t ⟨4 * s - 1, by omega⟩ i).val) =
        ∑ ℓ : Fin (4 * s), ∑ i ∈ (blkSlice p.length T a b ℓ)ᶜ, (t ℓ i).val := by
      rw [← 𝕐 (f := fun ℓ => ∑ i ∈ (blkSlice p.length T a b ℓ)ᶜ, (t ℓ i).val) h0_ne_l]
      refine 𝓴 (𝓭 _) fun ℓ _ hnot => ?_
      simp only [𝒵, 𝓩, not_or] at hnot
      have hlo : 0 < ℓ.val := by have hne1 := Fin.val_ne_of_ne hnot.1; dsimp only at hne1; omega
      have hhi : ℓ.val < 4 * s - 1 := by have hne2 := Fin.val_ne_of_ne hnot.2; dsimp only at hne2; have := ℓ.isLt; omega
      rw [hmid_full ℓ hlo hhi, 𝔑, 𝒴]
    have htot : (∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val) +
        (∑ ℓ : Fin (4 * s), ∑ i ∈ (blkSlice p.length T a b ℓ)ᶜ, (t ℓ i).val) = δ := by
      rw [← 𝖁, hδ_t]; exact 𝒼 rfl fun ℓ _ => 𝔅 _ _
    rw [← hpair] at htot; rw [← htot]; abel
  rw [hsumD_decomp]
  by_cases hap : a ≤ p.length
  · have h0_u : blkSlice p.length T a b ⟨0, by omega⟩ = 𝒝 :=
      blkSlice_eq_univ p.length T ⟨0, by omega⟩ (by rw [blkOff_zero]; exact hap) (by dsimp only; rw [zero_add]; omega)
    rw [h0_u, 𝔑, 𝒴, sub_zero]
    by_cases hbD : blkOff p.length T (4 * s) ≤ b
    ·
      have hl_u : blkSlice p.length T a b ⟨4 * s - 1, by omega⟩ = 𝒝 :=
        blkSlice_eq_univ p.length T ⟨4 * s - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; rw [heq_last]; exact hbD)
      rw [hl_u, 𝔑, 𝒴, sub_zero, sideSum,
        sideP_suf p hap (by omega), sideN_pre n (by omega) hbD hbA]
      let S_Z : ℤ := (p.take (p.length - a)).sum + centerInt k δ + (n.take (b - blkOff p.length T (4 * s))).sum
      have hcast : (((p.take (p.length - a)).sum : ℤ) : ZMod k) + (((n.take (b - blkOff p.length T (4 * s))).sum : ℤ) : ZMod k) + δ =
          (S_Z : ZMod k) := by dsimp only [S_Z]; push_cast; rw [centerInt_cast]; abel
      rw [hcast]
      have hne0 := hvalid_pn (p.length - a) (b - blkOff p.length T (4 * s)) (by omega) (by omega) (by omega)
      have ⟨hp1, hp2, _⟩ := take_bounds_p hk p hp_pos hp_sum_lt (show p.length - a ≤ p.length by omega)
      have ⟨hn1, hn2, _⟩ := take_bounds_n hk n hn_neg hn_sum_lt (show b - blkOff p.length T (4 * s) ≤ n.length by omega)
      intro h0; have hci := centerInt_of_int_hk hk (n := S_Z) (by dsimp only [S_Z]; omega) (by dsimp only [S_Z]; omega)
      rw [h0] at hci
      have : centerInt k (0 : ZMod k) = 0 := by simp [centerInt]
      omega
    ·
      push Not at hbD
      have hcl : (blkSlice p.length T a b ⟨4 * s - 1, by omega⟩)ᶜ =
          𝒝.filter fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
            (T ⟨4 * s - 1, by omega⟩).card - ((blkOff p.length T (4 * s) - b - 1) + 1) ≤ i.val := by
        ext i; simp only [blkSlice, 𝓺, 𝒜, 𝒞, true_and]; have := i.isLt; omega
      rw [hcl, sideSum, sideP_suf p hap (by omega), sideN_zero n (le_of_lt hbD), add_zero]
      intro h0
      have hsub : (∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
          (T ⟨4 * s - 1, by omega⟩).card - ((blkOff p.length T (4 * s) - b - 1) + 1) ≤ i.val), (t ⟨4 * s - 1, by omega⟩ i).val) - δ =
          (((p.take (p.length - a)).sum : ℤ) : ZMod k) := by
        have h1 : ((((p.take (p.length - a)).sum : ℤ) : ZMod k) + δ) -
            (∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨4 * s - 1, by omega⟩).card =>
              (T ⟨4 * s - 1, by omega⟩).card - ((blkOff p.length T (4 * s) - b - 1) + 1) ≤ i.val), (t ⟨4 * s - 1, by omega⟩ i).val) = 0 := by
          rw [← h0]; abel
        have h2 := eq_of_sub_eq_zero h1
        calc _ = ((((p.take (p.length - a)).sum : ℤ) : ZMod k) + δ) - δ := by rw [← h2]
          _ = (((p.take (p.length - a)).sum : ℤ) : ZMod k) := by abel
      have hci := (take_bounds_p hk p hp_pos hp_sum_lt (show p.length - a ≤ p.length by omega)).2.2
      exact hAccLast_p ⟨blkOff p.length T (4 * s) - b - 1, by omega⟩ (by rw [hsub, hci]; exact hISp_mem _ (by omega))
  · push Not at hap
    have hc0 : (blkSlice p.length T a b ⟨0, by omega⟩)ᶜ =
        𝒝.filter fun i : Fin (T ⟨0, by omega⟩).card => i.val < (a - p.length - 1) + 1 := by
      ext i; simp only [blkSlice, blkOff_zero, 𝓺, 𝒜, 𝒞, true_and]; have := i.isLt; omega
    by_cases hbD : blkOff p.length T (4 * s) ≤ b
    ·
      have hl_u : blkSlice p.length T a b ⟨4 * s - 1, by omega⟩ = 𝒝 :=
        blkSlice_eq_univ p.length T ⟨4 * s - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; rw [heq_last]; exact hbD)
      rw [hl_u, 𝔑, 𝒴, sub_zero, hc0, sideSum,
        sideP_zero p (le_of_lt hap), zero_add, sideN_pre n (by omega) hbD hbA]
      intro h0
      have hsub : (∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨0, by omega⟩).card =>
          i.val < (a - p.length - 1) + 1), (t ⟨0, by omega⟩ i).val) - δ =
          (((n.take (b - blkOff p.length T (4 * s))).sum : ℤ) : ZMod k) := by
        have h1 : ((((n.take (b - blkOff p.length T (4 * s))).sum : ℤ) : ZMod k) + δ) -
            (∑ i ∈ 𝒝.filter (fun i : Fin (T ⟨0, by omega⟩).card =>
              i.val < (a - p.length - 1) + 1), (t ⟨0, by omega⟩ i).val) = 0 := by rw [← h0]; abel
        have h2 := eq_of_sub_eq_zero h1
        calc _ = ((((n.take (b - blkOff p.length T (4 * s))).sum : ℤ) : ZMod k) + δ) - δ := by rw [← h2]
          _ = (((n.take (b - blkOff p.length T (4 * s))).sum : ℤ) : ZMod k) := by abel
      have hci := (take_bounds_n hk n hn_neg hn_sum_lt (show b - blkOff p.length T (4 * s) ≤ n.length by omega)).2.2
      exact hAcc0_n ⟨a - p.length - 1, by omega⟩ (by rw [hsub, hci]; exact hISn_mem _ (by omega))
    ·
      push Not at hbD
      rw [sideSum, sideP_zero p (le_of_lt hap), sideN_zero n (le_of_lt hbD), add_zero, zero_add]
      let S0 := ((blkSlice p.length T a b ⟨0, by omega⟩)ᶜ).image fun i => (t ⟨0, by omega⟩ i).val
      let Sl := ((blkSlice p.length T a b ⟨4 * s - 1, by omega⟩)ᶜ).image fun i => (t ⟨4 * s - 1, by omega⟩ i).val
      have hblk0 : blkIdx (⟨0, by omega⟩ : Fin (4 * s)) = ⟨0, by omega⟩ := by unfold blkIdx; simp [show 0 < 2 * s by omega]
      have hblkl : blkIdx (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) = ⟨s - 1, by omega⟩ := by
        unfold blkIdx; rw [dif_neg (by dsimp only; omega)]; exact Fin.ext (by dsimp only; omega)
      have hS0 : S0 ⊆ D ⟨0, by omega⟩ := fun x hx => by
        rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact hblk0 ▸ hT_sub_D ⟨0, by omega⟩ (t ⟨0, by omega⟩ i).2
      have hSl : Sl ⊆ D ⟨s - 1, by omega⟩ := fun x hx => by
        rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact hblkl ▸ hT_sub_D ⟨4 * s - 1, by omega⟩ (t ⟨4 * s - 1, by omega⟩ i).2
      have hdisj0l := 𝒹 hS0 (𝓋 hSl hD0_disj_Dl)
      rw [sum_slice_img, sum_slice_img]
      intro h0
      have heq_sum : ∑ x ∈ ({δ} : Finset (ZMod k)), x = ∑ x ∈ S0 ∪ Sl, x := by
        rw [𝔵, 𝓖 hdisj0l]; exact eq_of_sub_eq_zero (by rw [← h0]; abel)
      have hset := hδ_diss_fl.subsetSum_inj (𝒳.mpr (𝓆.mpr (𝕮.mpr (𝔫 _ _))))
        (𝒳.mpr (𝓆.mpr (Subset.trans (𝕶 hS0 hSl) (𝕗 _ _)))) heq_sum
      exact hδ_not_fl (𝕶 hS0 hSl (hset ▸ 𝓿 δ))

lemma caseC1_left {k K s : ℕ} (T : Fin (4 * s) → Finset (ZMod k)) (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ)
    (p n : List ℤ) (endD : ℕ) (hendD : endD = blkOff p.length T (4 * s))
    (h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card)
    (IS_p : Finset ℤ) (hISp_mem : ∀ u ≤ p.length, (p.take u).sum ∈ IS_p)
    (hTypeI_iiL : ∀ z ∈ IS_p, ∀ (j : ℕ) (hj : j + 1 < 4 * s) (sR : Bool) (SR : Finset (ZMod k)),
      SR.card ≤ K → (if sR then SR ⊆ T ⟨j + 1, by omega⟩ else SR ⊆ T ⟨j, by omega⟩) →
      (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => ℓ.val ≤ j), ∑ x ∈ T ℓ, x) +
      (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) ≠ 0)
    {a b : ℕ} (ℓ_max : Fin (4 * s)) (hj_next : ℓ_max.val + 1 < 4 * s)
    (ha_le_p : a ≤ p.length) (hb_lt_D : b < endD)
    (hmax_full : (T ℓ_max).card - K < (blkSlice p.length T a b ℓ_max).card)
    (hnext_small : (blkSlice p.length T a b ⟨ℓ_max.val + 1, hj_next⟩).card < K)
    (hb_hi_next : b < blkOff p.length T (ℓ_max.val + 2)) :
    sideSum p n endD a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val ≠ 0 := by
  subst hendD
  rcases ℓ_max with ⟨j, hj_lt⟩
  have hsj := blkOff_succ p.length T ⟨j, hj_lt⟩; dsimp only at hsj
  have hTj := h2K_lt_T ⟨j, hj_lt⟩
  have hb_lo : blkOff p.length T (j + 1) - K < b := by rw [blkSlice_card] at hmax_full; dsimp only at hmax_full; omega
  have hb_ge_p : p.length ≤ b := by
    have h1 := blkOff_mono p.length T (𝔇 j); rw [blkOff_zero] at h1; omega
  rw [sideSum, sideP_suf p ha_le_p hb_ge_p, sideN_zero n (le_of_lt hb_lt_D), add_zero]
  have hall_lt : ∀ ℓ : Fin (4 * s), ℓ.val < j → blkSlice p.length T a b ℓ = 𝒝 := fun ℓ hlt => by
    have h1 := blkOff_mono p.length T (𝔇 ℓ.val); rw [blkOff_zero] at h1
    have h2 := blkOff_mono p.length T (show ℓ.val + 1 ≤ j by omega)
    exact blkSlice_eq_univ p.length T ℓ (by omega) (by omega)
  by_cases hR : blkOff p.length T (j + 1) < b
  · let ℓR : Fin (4 * s) := ⟨j + 1, hj_next⟩
    let SR := (blkSlice p.length T a b ℓR).image fun idx => (t ℓR idx).val
    have hSR_sub : SR ⊆ T ℓR := fun x hx => by rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t ℓR idx).2
    have hSR_card : SR.card ≤ K := le_trans 𝒷 (le_of_lt hnext_small)
    have hℓj_u : blkSlice p.length T a b ⟨j, hj_lt⟩ = 𝒝 := by
      have h1 := blkOff_mono p.length T (𝔇 j); rw [blkOff_zero] at h1
      exact blkSlice_eq_univ p.length T ⟨j, hj_lt⟩ (by dsimp only; omega) (le_of_lt hR)
    have hsum_eq : ∑ ℓ : Fin (4 * s), ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
        (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => ℓ.val ≤ j), ∑ x ∈ T ℓ, x) + ∑ x ∈ SR, x := by
      let Aset := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => ℓ.val ≤ j
      have hnot_in : ℓR ∉ Aset := by simp [Aset, ℓR]
      rw [← 𝓴 (𝓭 (insert ℓR Aset)) (fun ℓ _ hnot => by
        simp only [Aset, 𝒵, 𝒜, 𝒞, true_and, not_or] at hnot
        have hgt : j + 2 ≤ ℓ.val := by have := Fin.val_ne_of_ne hnot.1; dsimp only [ℓR] at this; omega
        rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_of_lt (lt_of_lt_of_le hb_hi_next (blkOff_mono p.length T hgt)))), 𝒴])]
      rw [𝓵 hnot_in, add_comm, sum_slice_img]
      congr 1; refine 𝒼 rfl fun ℓ hℓ => ?_
      have hle := (𝒜.mp hℓ).2
      by_cases heq : ℓ = ⟨j, hj_lt⟩
      · subst heq; rw [hℓj_u, sum_full_T]
      · rw [hall_lt ℓ (by have := Fin.val_ne_of_ne heq; dsimp only at this; omega), sum_full_T]
    rw [hsum_eq, ← add_assoc]
    exact hTypeI_iiL _ (hISp_mem (p.length - a) (by omega)) j hj_next true SR hSR_card hSR_sub
  · push Not at hR
    let SR := (blkSlice p.length T a b ⟨j, hj_lt⟩)ᶜ.image fun idx => (t ⟨j, hj_lt⟩ idx).val
    have hSR_sub : SR ⊆ T ⟨j, hj_lt⟩ := fun x hx => by rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t ⟨j, hj_lt⟩ idx).2
    have hSR_card : SR.card ≤ K := by
      have hc : ((blkSlice p.length T a b ⟨j, hj_lt⟩)ᶜ).card = (T ⟨j, hj_lt⟩).card - (blkSlice p.length T a b ⟨j, hj_lt⟩).card := by
        rw [𝔝, 𝓉]
      exact le_trans 𝒷 (by omega)
    have hsum_eq : ∑ ℓ : Fin (4 * s), ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
        (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => ℓ.val ≤ j), ∑ x ∈ T ℓ, x) + -(∑ x ∈ SR, x) := by
      let Aset := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => ℓ.val ≤ j
      rw [← 𝓴 (𝓭 Aset) (fun ℓ _ hnot => by
        simp only [Aset, 𝒜, 𝒞, true_and] at hnot
        rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_trans hR (blkOff_mono p.length T (by omega)))), 𝒴])]
      have hmemj : (⟨j, hj_lt⟩ : Fin (4 * s)) ∈ Aset := 𝒜.mpr ⟨𝒞 _, le_refl _⟩
      rw [← 𝓓 Aset _ hmemj, ← 𝓓 Aset (fun ℓ => ∑ x ∈ T ℓ, x) hmemj]
      have hrest : ∑ ℓ ∈ Aset.erase ⟨j, hj_lt⟩, ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
          ∑ ℓ ∈ Aset.erase ⟨j, hj_lt⟩, ∑ x ∈ T ℓ, x := 𝒼 rfl fun ℓ hℓ => by
        have hne := (𝒾.mp hℓ).1; have hle := (𝒜.mp (𝒾.mp hℓ).2).2
        rw [hall_lt ℓ (by have := Fin.val_ne_of_ne hne; dsimp only at this; omega), sum_full_T]
      have hcomp := 𝔅 (blkSlice p.length T a b ⟨j, hj_lt⟩) (fun idx => (t ⟨j, hj_lt⟩ idx).val)
      rw [sum_full_T, sum_slice_img T t ⟨j, hj_lt⟩ (blkSlice p.length T a b ⟨j, hj_lt⟩)ᶜ] at hcomp; rw [hrest, ← hcomp]; abel
    rw [hsum_eq, ← add_assoc]
    exact hTypeI_iiL _ (hISp_mem (p.length - a) (by omega)) j hj_next false SR hSR_card hSR_sub

lemma caseC2_right {k K s : ℕ} (T : Fin (4 * s) → Finset (ZMod k)) (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ)
    (p n : List ℤ) (endD : ℕ) (hendD : endD = blkOff p.length T (4 * s))
    (h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card)
    (IS_n : Finset ℤ) (hISn_mem : ∀ v ≤ n.length, (n.take v).sum ∈ IS_n)
    (hTypeI_iiR : ∀ z ∈ IS_n, ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < 4 * s) (sL : Bool) (SL : Finset (ZMod k)),
      SL.card ≤ K → (if sL then SL ⊆ T ⟨i - 1, by omega⟩ else SL ⊆ T ⟨i, by omega⟩) →
      (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val), ∑ x ∈ T ℓ, x) +
      (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) ≠ 0)
    {a b : ℕ} (hbA : b ≤ endD + n.length) (ℓ_min : Fin (4 * s)) (hi_pos : 0 < ℓ_min.val)
    (ha_gt_p : p.length < a) (hb_ge_D : endD ≤ b)
    (hmin_full : (T ℓ_min).card - K < (blkSlice p.length T a b ℓ_min).card)
    (hprev_small : (blkSlice p.length T a b ⟨ℓ_min.val - 1, by omega⟩).card < K)
    (ha_lo_prev : blkOff p.length T (ℓ_min.val - 1) < a) :
    sideSum p n endD a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val ≠ 0 := by
  subst hendD
  rcases ℓ_min with ⟨i, hi_lt⟩
  have hsi := blkOff_succ p.length T ⟨i, hi_lt⟩; dsimp only at hsi
  have hTi := h2K_lt_T ⟨i, hi_lt⟩
  have ha_hi : a < blkOff p.length T i + K := by rw [blkSlice_card] at hmin_full; dsimp only at hmin_full; omega
  have ha_le_D : a ≤ blkOff p.length T (4 * s) := by have := blkOff_mono p.length T (show i + 1 ≤ 4 * s by omega); omega
  rw [sideSum, sideP_zero p (le_of_lt ha_gt_p), zero_add, sideN_pre n ha_le_D hb_ge_D hbA]
  have hall_gt : ∀ ℓ : Fin (4 * s), i < ℓ.val → blkSlice p.length T a b ℓ = 𝒝 := fun ℓ hgt => by
    have h1 := blkOff_mono p.length T (show i + 1 ≤ ℓ.val by omega)
    have h2 := blkOff_mono p.length T (show ℓ.val + 1 ≤ 4 * s by exact ℓ.isLt)
    exact blkSlice_eq_univ p.length T ℓ (by omega) (by omega)
  by_cases hL : a < blkOff p.length T i
  · let ℓL : Fin (4 * s) := ⟨i - 1, by omega⟩
    let SL := (blkSlice p.length T a b ℓL).image fun idx => (t ℓL idx).val
    have hSL_sub : SL ⊆ T ℓL := fun x hx => by rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t ℓL idx).2
    have hSL_card : SL.card ≤ K := le_trans 𝒷 (le_of_lt hprev_small)
    have hℓi_u : blkSlice p.length T a b ⟨i, hi_lt⟩ = 𝒝 := by
      have h2 := blkOff_mono p.length T (show i + 1 ≤ 4 * s by omega)
      exact blkSlice_eq_univ p.length T ⟨i, hi_lt⟩ (le_of_lt hL) (by dsimp only; omega)
    have hsum_eq : ∑ ℓ : Fin (4 * s), ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
        (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val), ∑ x ∈ T ℓ, x) + ∑ x ∈ SL, x := by
      let Aset := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => i ≤ ℓ.val
      have hnot_in : ℓL ∉ Aset := by simp only [Aset, ℓL, 𝒜, 𝒞, true_and]; dsimp only at hi_pos ⊢; omega
      rw [← 𝓴 (𝓭 (insert ℓL Aset)) (fun ℓ _ hnot => by
        simp only [Aset, 𝒵, 𝒜, 𝒞, true_and, not_or] at hnot
        have hlt : ℓ.val + 1 ≤ i - 1 := by have := Fin.val_ne_of_ne hnot.1; dsimp only [ℓL] at this; omega
        rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_of_lt (lt_of_le_of_lt (blkOff_mono p.length T hlt) ha_lo_prev))), 𝒴])]
      rw [𝓵 hnot_in, add_comm, sum_slice_img]
      congr 1; refine 𝒼 rfl fun ℓ hℓ => ?_
      have hge := (𝒜.mp hℓ).2
      by_cases heq : ℓ = ⟨i, hi_lt⟩
      · subst heq; rw [hℓi_u, sum_full_T]
      · rw [hall_gt ℓ (by have := Fin.val_ne_of_ne heq; dsimp only at this; omega), sum_full_T]
    rw [hsum_eq, ← add_assoc]
    exact hTypeI_iiR _ (hISn_mem (b - blkOff p.length T (4 * s)) (by omega)) i hi_pos hi_lt true SL hSL_card hSL_sub
  · push Not at hL
    let SL := (blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ.image fun idx => (t ⟨i, hi_lt⟩ idx).val
    have hSL_sub : SL ⊆ T ⟨i, hi_lt⟩ := fun x hx => by rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t ⟨i, hi_lt⟩ idx).2
    have hSL_card : SL.card ≤ K := by
      have hc : ((blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ).card = (T ⟨i, hi_lt⟩).card - (blkSlice p.length T a b ⟨i, hi_lt⟩).card := by
        rw [𝔝, 𝓉]
      exact le_trans 𝒷 (by omega)
    have hsum_eq : ∑ ℓ : Fin (4 * s), ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
        (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val), ∑ x ∈ T ℓ, x) + -(∑ x ∈ SL, x) := by
      let Aset := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => i ≤ ℓ.val
      rw [← 𝓴 (𝓭 Aset) (fun ℓ _ hnot => by
        simp only [Aset, 𝒜, 𝒞, true_and] at hnot
        rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_trans (blkOff_mono p.length T (by omega)) hL)), 𝒴])]
      have hmemi : (⟨i, hi_lt⟩ : Fin (4 * s)) ∈ Aset := 𝒜.mpr ⟨𝒞 _, le_refl _⟩
      rw [← 𝓓 Aset _ hmemi, ← 𝓓 Aset (fun ℓ => ∑ x ∈ T ℓ, x) hmemi]
      have hrest : ∑ ℓ ∈ Aset.erase ⟨i, hi_lt⟩, ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
          ∑ ℓ ∈ Aset.erase ⟨i, hi_lt⟩, ∑ x ∈ T ℓ, x := 𝒼 rfl fun ℓ hℓ => by
        have hne := (𝒾.mp hℓ).1; have hge := (𝒜.mp (𝒾.mp hℓ).2).2
        rw [hall_gt ℓ (by have := Fin.val_ne_of_ne hne; dsimp only at this; omega), sum_full_T]
      have hcomp := 𝔅 (blkSlice p.length T a b ⟨i, hi_lt⟩) (fun idx => (t ⟨i, hi_lt⟩ idx).val)
      rw [sum_full_T, sum_slice_img T t ⟨i, hi_lt⟩ (blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ] at hcomp; rw [hrest, ← hcomp]; abel
    rw [hsum_eq, ← add_assoc]
    exact hTypeI_iiR _ (hISn_mem (b - blkOff p.length T (4 * s)) (by omega)) i hi_pos hi_lt false SL hSL_card hSL_sub

lemma caseC3_mid {k K s : ℕ} (T : Fin (4 * s) → Finset (ZMod k)) (t : ∀ ℓ : Fin (4 * s), Fin (T ℓ).card ≃ T ℓ)
    (p n : List ℤ) (endD : ℕ) (hendD : endD = blkOff p.length T (4 * s))
    (h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card)
    (hTypeI_i : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < 4 * s) (_hprop : ¬(i = 0 ∧ j = 4 * s - 1))
      (sL sR : Bool) (SL SR : Finset (ZMod k)),
      SL.card ≤ K → SR.card ≤ K →
      (sL = true → ∃ _ : 0 < i, SL ⊆ T ⟨i - 1, by omega⟩) → (sL = false → SL ⊆ T ⟨i, by omega⟩) →
      (sR = true → ∃ _ : j + 1 < 4 * s, SR ⊆ T ⟨j + 1, by omega⟩) → (sR = false → SR ⊆ T ⟨j, by omega⟩) →
      (i = j → sL = false → sR = false → Disjoint SL SR) →
      (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j), ∑ x ∈ T ℓ, x) +
      (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) +
      (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) ≠ 0)
    {a b : ℕ} (hab : a < b) (ha_gt_p : p.length < a) (hb_lt_D : b < endD)
    (ℓ_min ℓ_max : Fin (4 * s)) (hij : ℓ_min.val ≤ ℓ_max.val)
    (hprop_ij : ¬(ℓ_min.val = 0 ∧ ℓ_max.val = 4 * s - 1))
    (hmin_full : (T ℓ_min).card - K < (blkSlice p.length T a b ℓ_min).card)
    (hmax_full : (T ℓ_max).card - K < (blkSlice p.length T a b ℓ_max).card)
    (hsmall_out : ∀ ℓ : Fin (4 * s), ¬(ℓ_min.val ≤ ℓ.val ∧ ℓ.val ≤ ℓ_max.val) → (blkSlice p.length T a b ℓ).card < K)
    (ha_lo_prev : 0 < ℓ_min.val → blkOff p.length T (ℓ_min.val - 1) < a)
    (hb_hi_next : ℓ_max.val + 1 < 4 * s → b < blkOff p.length T (ℓ_max.val + 2)) :
    sideSum p n endD a b + ∑ ℓ : Fin (4 * s), ∑ i ∈ blkSlice p.length T a b ℓ, (t ℓ i).val ≠ 0 := by
  subst hendD
  rcases ℓ_min with ⟨i, hi_lt⟩
  rcases ℓ_max with ⟨j, hj_lt⟩
  dsimp only at hij hprop_ij hmin_full hmax_full hsmall_out ha_lo_prev hb_hi_next
  have hsi := blkOff_succ p.length T ⟨i, hi_lt⟩; dsimp only at hsi
  have hsj := blkOff_succ p.length T ⟨j, hj_lt⟩; dsimp only at hsj
  have hTi := h2K_lt_T ⟨i, hi_lt⟩; have hTj := h2K_lt_T ⟨j, hj_lt⟩
  have ha_hi : a < blkOff p.length T i + K := by rw [blkSlice_card] at hmin_full; dsimp only at hmin_full; omega
  have hb_lo : blkOff p.length T (j + 1) - K < b := by rw [blkSlice_card] at hmax_full; dsimp only at hmax_full; omega
  rw [sideSum, sideP_zero p (le_of_lt ha_gt_p), sideN_zero n (le_of_lt hb_lt_D), add_zero, zero_add]
  let sL : Bool := decide (a < blkOff p.length T i)
  let sR : Bool := decide (blkOff p.length T (j + 1) < b)
  have hsL_pos : sL = true → 0 < i := fun h => by
    have hlt := of_decide_eq_true h; by_contra hi0
    have heq : i = 0 := by omega
    rw [heq, blkOff_zero] at hlt; omega
  have hsR_lt : sR = true → j + 1 < 4 * s := fun h => by
    have hgt := of_decide_eq_true h; by_contra hj1
    have heq : j + 1 = 4 * s := by omega
    rw [heq] at hgt; omega
  let SL : Finset (ZMod k) :=
    if h : sL = true then (blkSlice p.length T a b ⟨i - 1, by have := hsL_pos h; omega⟩).image fun idx => (t _ idx).val
    else (𝒝.filter fun idx : Fin (T ⟨i, hi_lt⟩).card => blkOff p.length T i + idx.val < a).image fun idx => (t ⟨i, hi_lt⟩ idx).val
  let SR : Finset (ZMod k) :=
    if h : sR = true then (blkSlice p.length T a b ⟨j + 1, hsR_lt h⟩).image fun idx => (t _ idx).val
    else (𝒝.filter fun idx : Fin (T ⟨j, hj_lt⟩).card => b ≤ blkOff p.length T j + idx.val).image fun idx => (t ⟨j, hj_lt⟩ idx).val
  have hSL_card : SL.card ≤ K := by
    dsimp only [SL]; split_ifs with h
    · exact le_trans 𝒷 (le_of_lt (hsmall_out ⟨i - 1, by have := hsL_pos h; omega⟩ (by dsimp only; have := hsL_pos h; omega)))
    · have hsub : (𝒝.filter fun idx : Fin (T ⟨i, hi_lt⟩).card => blkOff p.length T i + idx.val < a) ⊆ (blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ := by
        intro idx hidx; simp only [blkSlice, 𝓺, 𝒜, 𝒞, true_and] at hidx ⊢; omega
      have hc : ((blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ).card = (T ⟨i, hi_lt⟩).card - (blkSlice p.length T a b ⟨i, hi_lt⟩).card := by
        rw [𝔝, 𝓉]
      exact le_trans 𝒷 (le_trans (𝒤 hsub) (by omega))
  have hSR_card : SR.card ≤ K := by
    dsimp only [SR]; split_ifs with h
    · exact le_trans 𝒷 (le_of_lt (hsmall_out ⟨j + 1, hsR_lt h⟩ (by dsimp only; omega)))
    · have hsub : (𝒝.filter fun idx : Fin (T ⟨j, hj_lt⟩).card => b ≤ blkOff p.length T j + idx.val) ⊆ (blkSlice p.length T a b ⟨j, hj_lt⟩)ᶜ := by
        intro idx hidx; simp only [blkSlice, 𝓺, 𝒜, 𝒞, true_and] at hidx ⊢; omega
      have hc : ((blkSlice p.length T a b ⟨j, hj_lt⟩)ᶜ).card = (T ⟨j, hj_lt⟩).card - (blkSlice p.length T a b ⟨j, hj_lt⟩).card := by
        rw [𝔝, 𝓉]
      exact le_trans 𝒷 (le_trans (𝒤 hsub) (by omega))
  let S_int := (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j
  have hsum_ident : ∑ ℓ : Fin (4 * s), ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
      (∑ ℓ ∈ S_int, ∑ x ∈ T ℓ, x) +
      (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) +
      (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) := by
    rw [← 𝔅 S_int (fun ℓ => ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val)]
    have hout_sum : ∑ ℓ ∈ S_intᶜ, ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
        (if sL then ∑ x ∈ SL, x else 0) + (if sR then ∑ x ∈ SR, x else 0) := by
      have hpart_out : S_intᶜ = S_intᶜ.filter (fun ℓ => ℓ.val < i) ∪ S_intᶜ.filter (fun ℓ => j < ℓ.val) := by
        ext ℓ; simp only [S_int, 𝒸, 𝒜, 𝓺, 𝒞, true_and]; omega
      have hdisj_out : Disjoint (S_intᶜ.filter (fun ℓ => ℓ.val < i)) (S_intᶜ.filter (fun ℓ => j < ℓ.val)) := by
        rw [𝓘]; intro ℓ _ h1 h2; omega
      rw [hpart_out, 𝓖 hdisj_out]; congr 1
      · cases hsLv : sL
        · have ha_ge : blkOff p.length T i ≤ a := by
            by_contra hlt; have : sL = true := decide_eq_true (ą hlt); rw [hsLv] at this; cases this
          simp only [𝓢, ↓reduceIte]
          exact 𝕅 fun ℓ hℓ => by
            have := (𝒜.mp hℓ).2
            rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_trans (blkOff_mono p.length T (by omega)) ha_ge)), 𝒴]
        · simp only [↓reduceIte]
          let ℓL : Fin (4 * s) := ⟨i - 1, by have := hsL_pos hsLv; omega⟩
          rw [𝔞 ℓL]
          · dsimp only [SL]; rw [dif_pos hsLv, sum_slice_img]
          · intro ℓ hℓ hne
            have hlt := (𝒜.mp hℓ).2; have hv := Fin.val_ne_of_ne hne; dsimp only [ℓL] at hv
            have hgt := ha_lo_prev (hsL_pos hsLv)
            rw [blkSlice_eq_empty p.length T ℓ (Or.inr (le_of_lt (lt_of_le_of_lt (blkOff_mono p.length T (by omega)) hgt))), 𝒴]
          · intro h; exfalso; apply h; simp only [S_int, 𝒜, 𝓺, 𝒞, true_and]; dsimp only [ℓL]; have := hsL_pos hsLv; omega
      · cases hsRv : sR
        · have hb_le : b ≤ blkOff p.length T (j + 1) := by
            by_contra hgt; have : sR = true := decide_eq_true (ą hgt); rw [hsRv] at this; cases this
          simp only [𝓢, ↓reduceIte]
          exact 𝕅 fun ℓ hℓ => by
            have := (𝒜.mp hℓ).2
            rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_trans hb_le (blkOff_mono p.length T (by omega)))), 𝒴]
        · simp only [↓reduceIte]
          let ℓR : Fin (4 * s) := ⟨j + 1, hsR_lt hsRv⟩
          rw [𝔞 ℓR]
          · dsimp only [SR]; rw [dif_pos hsRv, sum_slice_img]
          · intro ℓ hℓ hne
            have hgt := (𝒜.mp hℓ).2; have hv := Fin.val_ne_of_ne hne; dsimp only [ℓR] at hv
            have hlt := hb_hi_next (hsR_lt hsRv)
            rw [blkSlice_eq_empty p.length T ℓ (Or.inl (le_of_lt (lt_of_lt_of_le hlt (blkOff_mono p.length T (by omega))))), 𝒴]
          · intro h; exfalso; apply h; simp only [S_int, 𝒜, 𝓺, 𝒞, true_and]; dsimp only [ℓR]; omega
    have hcomp_all : (∑ ℓ ∈ S_int, ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val) +
        (∑ ℓ ∈ S_int, ∑ idx ∈ (blkSlice p.length T a b ℓ)ᶜ, (t ℓ idx).val) = ∑ ℓ ∈ S_int, ∑ x ∈ T ℓ, x := by
      rw [← 𝖁]; exact 𝒼 rfl fun ℓ _ => by rw [𝔅, sum_full_T]
    have hcomp_val : ∑ ℓ ∈ S_int, ∑ idx ∈ (blkSlice p.length T a b ℓ)ᶜ, (t ℓ idx).val =
        (if sL then 0 else ∑ x ∈ SL, x) + (if sR then 0 else ∑ x ∈ SR, x) := by
      by_cases hij_eq : i = j
      · subst hij_eq
        have hsing : S_int = {⟨i, hi_lt⟩} := by
          ext ℓ; simp only [S_int, 𝒜, 𝒞, true_and, 𝓩]
          exact ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by subst h; dsimp only; omega⟩
        rw [hsing, 𝔵]
        let cL := (𝒝 : Finset (Fin (T ⟨i, hi_lt⟩).card)).filter fun idx => blkOff p.length T i + idx.val < a
        let cR := (𝒝 : Finset (Fin (T ⟨i, hi_lt⟩).card)).filter fun idx => b ≤ blkOff p.length T i + idx.val
        have hcp : (blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ = cL ∪ cR := by
          ext idx; simp only [blkSlice, cL, cR, 𝓺, 𝒸, 𝒜, 𝒞, true_and]; omega
        have hcd : Disjoint cL cR := by rw [𝓘]; intro idx _ h1 h2; omega
        rw [hcp, 𝓖 hcd]; congr 1
        · cases hsLv : sL
          · simp only [𝓢, ↓reduceIte]; dsimp only [SL]; rw [dif_neg (by simp [hsLv]), sum_slice_img]
          · simp only [↓reduceIte]; have ha_lt := of_decide_eq_true hsLv
            have he : cL = ∅ := by ext idx; simp only [cL, 𝒜, 𝒞, true_and, 𝓣, iff_false]; omega
            rw [he, 𝒴]
        · cases hsRv : sR
          · simp only [𝓢, ↓reduceIte]; dsimp only [SR]; rw [dif_neg (by simp [hsRv]), sum_slice_img]
          · simp only [↓reduceIte]; have hb_gt := of_decide_eq_true hsRv
            have he : cR = ∅ := by
              ext idx; simp only [cR, 𝒜, 𝒞, true_and, 𝓣, iff_false]
              have := idx.isLt; omega
            rw [he, 𝒴]
      · have hne_mm : (⟨i, hi_lt⟩ : Fin (4 * s)) ≠ ⟨j, hj_lt⟩ := fun h => hij_eq (congrArg Fin.val h)
        have hpair_sub : ({⟨i, hi_lt⟩, ⟨j, hj_lt⟩} : Finset (Fin (4 * s))) ⊆ S_int := by
          intro ℓ hℓ; simp only [𝒵, 𝓩] at hℓ
          rcases hℓ with rfl | rfl <;> (simp only [S_int, 𝒜, 𝒞, true_and]; omega)
        rw [← 𝓴 hpair_sub (fun ℓ hℓ hnot => by
          simp only [𝒵, 𝓩, not_or] at hnot
          have h12 := (𝒜.mp hℓ).2
          have hgt : i < ℓ.val := by have := Fin.val_ne_of_ne hnot.1; dsimp only at this; omega
          have hlt : ℓ.val < j := by have := Fin.val_ne_of_ne hnot.2; dsimp only at this; omega
          have hlo := blkOff_mono p.length T (show i + 1 ≤ ℓ.val by omega)
          have hhi := blkOff_mono p.length T (show ℓ.val + 1 ≤ j by omega)
          rw [blkSlice_eq_univ p.length T ℓ (by omega) (by omega), 𝔑, 𝒴])]
        rw [𝕐 hne_mm]; congr 1
        · have hbi : blkOff p.length T (i + 1) ≤ b := by have := blkOff_mono p.length T (show i + 1 ≤ j by omega); omega
          cases hsLv : sL
          · simp only [𝓢, ↓reduceIte]
            have hceq : (blkSlice p.length T a b ⟨i, hi_lt⟩)ᶜ =
                𝒝.filter fun idx : Fin (T ⟨i, hi_lt⟩).card => blkOff p.length T i + idx.val < a := by
              ext idx; simp only [blkSlice, 𝓺, 𝒜, 𝒞, true_and]; have := idx.isLt; omega
            dsimp only [SL]; rw [dif_neg (by simp [hsLv]), hceq, sum_slice_img]
          · simp only [↓reduceIte]
            rw [blkSlice_eq_univ p.length T ⟨i, hi_lt⟩ (le_of_lt (of_decide_eq_true hsLv)) hbi, 𝔑, 𝒴]
        · have haj : a ≤ blkOff p.length T j := by have := blkOff_mono p.length T (show i + 1 ≤ j by omega); omega
          cases hsRv : sR
          · simp only [𝓢, ↓reduceIte]
            have hceq : (blkSlice p.length T a b ⟨j, hj_lt⟩)ᶜ =
                𝒝.filter fun idx : Fin (T ⟨j, hj_lt⟩).card => b ≤ blkOff p.length T j + idx.val := by
              ext idx; simp only [blkSlice, 𝓺, 𝒜, 𝒞, true_and]; omega
            dsimp only [SR]; rw [dif_neg (by simp [hsRv]), hceq, sum_slice_img]
          · simp only [↓reduceIte]
            rw [blkSlice_eq_univ p.length T ⟨j, hj_lt⟩ haj (le_of_lt (of_decide_eq_true hsRv)), 𝔑, 𝒴]
    have hin_sum : ∑ ℓ ∈ S_int, ∑ idx ∈ blkSlice p.length T a b ℓ, (t ℓ idx).val =
        (∑ ℓ ∈ S_int, ∑ x ∈ T ℓ, x) - (if sL then 0 else ∑ x ∈ SL, x) - (if sR then 0 else ∑ x ∈ SR, x) := by
      rw [hcomp_val] at hcomp_all; rw [← hcomp_all]; abel
    rw [hin_sum, hout_sum]
    cases sL <;> cases sR <;> (simp only [𝓢, ↓reduceIte]; abel)
  rw [hsum_ident]
  refine hTypeI_i i j hij hj_lt hprop_ij sL sR SL SR hSL_card hSR_card ?_ ?_ ?_ ?_ ?_
  · intro h; exact ⟨hsL_pos h, by dsimp only [SL]; rw [dif_pos h]; intro x hx; rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t _ idx).2⟩
  · intro h; dsimp only [SL]; rw [dif_neg (by simp [h])]; intro x hx; rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t ⟨i, hi_lt⟩ idx).2
  · intro h; exact ⟨hsR_lt h, by dsimp only [SR]; rw [dif_pos h]; intro x hx; rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t _ idx).2⟩
  · intro h; dsimp only [SR]; rw [dif_neg (by simp [h])]; intro x hx; rcases 𝒠.mp hx with ⟨idx, _, rfl⟩; exact (t ⟨j, hj_lt⟩ idx).2
  · intro hij_eq hsL_f hsR_f
    subst hij_eq
    dsimp only [SL, SR]; rw [dif_neg (by simp [hsL_f]), dif_neg (by simp [hsR_f]), 𝒢]
    intro x hx1 hx2
    rcases 𝒠.mp hx1 with ⟨idx₁, h1, rfl⟩
    rcases 𝒠.mp hx2 with ⟨idx₂, h2, heq⟩
    have hidx := (t ⟨i, hi_lt⟩).injective (Subtype.ext heq.symm); subst hidx
    have h1' := (𝒜.mp h1).2; have h2' := (𝒜.mp h2).2; omega

lemma sfull_interval_classify {k K s : ℕ} (hs : 3 ≤ s) (hK_pos : 0 < K)
    (T : Fin (4 * s) → Finset (ZMod k)) (p_len endD : ℕ) (hendD : endD = blkOff p_len T (4 * s))
    (h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card)
    {a b : ℕ}
    (hnoT2 : ∀ ℓ : Fin (4 * s), ¬(K ≤ (blkSlice p_len T a b ℓ).card ∧ (blkSlice p_len T a b ℓ).card ≤ (T ℓ).card - K)) :
    (∀ ℓ : Fin (4 * s), (blkSlice p_len T a b ℓ).card < K) ∨
    ((T ⟨0, by omega⟩).card - K < (blkSlice p_len T a b ⟨0, by omega⟩).card ∧
     (T ⟨4 * s - 1, by omega⟩).card - K < (blkSlice p_len T a b ⟨4 * s - 1, by omega⟩).card) ∨
    (∃ (ℓ_max : Fin (4 * s)) (hj_next : ℓ_max.val + 1 < 4 * s),
      a ≤ p_len ∧ b < endD ∧
      (T ℓ_max).card - K < (blkSlice p_len T a b ℓ_max).card ∧
      (blkSlice p_len T a b ⟨ℓ_max.val + 1, hj_next⟩).card < K ∧
      b < blkOff p_len T (ℓ_max.val + 2)) ∨
    (∃ (ℓ_min : Fin (4 * s)) (hi_pos : 0 < ℓ_min.val),
      p_len < a ∧ endD ≤ b ∧
      (T ℓ_min).card - K < (blkSlice p_len T a b ℓ_min).card ∧
      (blkSlice p_len T a b ⟨ℓ_min.val - 1, by omega⟩).card < K ∧
      blkOff p_len T (ℓ_min.val - 1) < a) ∨
    (∃ (ℓ_min ℓ_max : Fin (4 * s)),
      p_len < a ∧ b < endD ∧ ℓ_min.val ≤ ℓ_max.val ∧ ¬(ℓ_min.val = 0 ∧ ℓ_max.val = 4 * s - 1) ∧
      (T ℓ_min).card - K < (blkSlice p_len T a b ℓ_min).card ∧
      (T ℓ_max).card - K < (blkSlice p_len T a b ℓ_max).card ∧
      (∀ ℓ : Fin (4 * s), ¬(ℓ_min.val ≤ ℓ.val ∧ ℓ.val ≤ ℓ_max.val) → (blkSlice p_len T a b ℓ).card < K) ∧
      (0 < ℓ_min.val → blkOff p_len T (ℓ_min.val - 1) < a) ∧
      (ℓ_max.val + 1 < 4 * s → b < blkOff p_len T (ℓ_max.val + 2))) := by
  classical
  let S_full : Finset (Fin (4 * s)) := 𝒝.filter fun ℓ => (T ℓ).card - K < (blkSlice p_len T a b ℓ).card
  have hsmall_of_not : ∀ ℓ : Fin (4 * s), ℓ ∉ S_full → (blkSlice p_len T a b ℓ).card < K := fun ℓ hnot => by
    have hle : (blkSlice p_len T a b ℓ).card ≤ (T ℓ).card - K := by
      by_contra hgt; push Not at hgt; exact hnot (𝒜.mpr ⟨𝒞 _, hgt⟩)
    by_contra hge; push Not at hge; exact hnoT2 ℓ ⟨hge, hle⟩
  have hfull_of_in : ∀ ℓ : Fin (4 * s), a ≤ blkOff p_len T ℓ.val → blkOff p_len T (ℓ.val + 1) ≤ b → ℓ ∈ S_full := fun ℓ h1 h2 => by
    refine 𝒜.mpr ⟨𝒞 _, ?_⟩
    rw [blkSlice_eq_univ p_len T ℓ h1 h2, 𝓊, 𝓉]; have := h2K_lt_T ℓ; omega
  by_cases hSf_emp : S_full = ∅
  · exact Or.inl fun ℓ => hsmall_of_not ℓ (by rw [hSf_emp]; exact 𝓣 _)
  · by_cases hSf_all : S_full = 𝒝
    · have h0_in : (⟨0, by omega⟩ : Fin (4 * s)) ∈ S_full := by rw [hSf_all]; exact 𝒞 _
      have hl_in : (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) ∈ S_full := by rw [hSf_all]; exact 𝒞 _
      exact Or.inr (Or.inl ⟨(𝒜.mp h0_in).2, (𝒜.mp hl_in).2⟩)
    · have hSf_ne : S_full.Nonempty := 𝓸.mpr hSf_emp
      obtain ⟨ℓ_min, hmin_mem, hmin_le⟩ : ∃ x ∈ S_full, ∀ ℓ ∈ S_full, x.val ≤ ℓ.val :=
        ⟨S_full.min' hSf_ne, 𝕪 S_full hSf_ne, fun ℓ hℓ => 𝕴 S_full ℓ hℓ⟩
      obtain ⟨ℓ_max, hmax_mem, hmax_ge⟩ : ∃ x ∈ S_full, ∀ ℓ ∈ S_full, ℓ.val ≤ x.val :=
        ⟨S_full.max' hSf_ne, 𝕑 S_full hSf_ne, fun ℓ hℓ => 𝕖 S_full ℓ hℓ⟩
      have hij : ℓ_min.val ≤ ℓ_max.val := hmin_le ℓ_max hmax_mem
      have hmin_full := (𝒜.mp hmin_mem).2
      have hmax_full := (𝒜.mp hmax_mem).2
      have hSf_eq : S_full = (𝒝 : Finset (Fin (4 * s))).filter fun ℓ => ℓ_min.val ≤ ℓ.val ∧ ℓ.val ≤ ℓ_max.val := by
        ext ℓ; simp only [𝒜, 𝒞, true_and]
        constructor
        · intro hℓ; exact ⟨hmin_le ℓ hℓ, hmax_ge ℓ hℓ⟩
        · rintro ⟨h1, h2⟩
          by_cases heq1 : ℓ = ℓ_min; · subst heq1; exact hmin_mem
          by_cases heq2 : ℓ = ℓ_max; · subst heq2; exact hmax_mem
          have hlt1 : ℓ_min.val < ℓ.val := by have := Fin.val_ne_of_ne heq1; omega
          have hlt2 : ℓ.val < ℓ_max.val := by have := Fin.val_ne_of_ne heq2; omega
          have hmin_pos : 0 < (blkSlice p_len T a b ℓ_min).card := by have := h2K_lt_T ℓ_min; omega
          have hmax_pos : 0 < (blkSlice p_len T a b ℓ_max).card := by have := h2K_lt_T ℓ_max; omega
          rw [blkSlice_card] at hmin_pos hmax_pos
          have ha_le : a ≤ blkOff p_len T ℓ.val := by have := blkOff_mono p_len T (show ℓ_min.val + 1 ≤ ℓ.val by omega); omega
          have hb_ge : blkOff p_len T (ℓ.val + 1) ≤ b := by have := blkOff_mono p_len T (show ℓ.val + 1 ≤ ℓ_max.val by omega); omega
          exact hfull_of_in ℓ ha_le hb_ge
      have hprop_ij : ¬(ℓ_min.val = 0 ∧ ℓ_max.val = 4 * s - 1) := fun ⟨h1, h2⟩ => hSf_all (by
        rw [hSf_eq]; ext ℓ; simp only [𝒜, 𝒞, true_and, iff_true]; have := ℓ.isLt; omega)
      have hmin_lt_b : blkOff p_len T ℓ_min.val < b := by
        have hpos : 0 < (blkSlice p_len T a b ℓ_min).card := by have := h2K_lt_T ℓ_min; omega
        rw [blkSlice_card] at hpos; omega
      have ha_lt_min1 : a < blkOff p_len T (ℓ_min.val + 1) := by
        have hpos : 0 < (blkSlice p_len T a b ℓ_min).card := by have := h2K_lt_T ℓ_min; omega
        rw [blkSlice_card] at hpos; omega
      have hmax_lt_b : blkOff p_len T ℓ_max.val < b := by
        have hpos : 0 < (blkSlice p_len T a b ℓ_max).card := by have := h2K_lt_T ℓ_max; omega
        rw [blkSlice_card] at hpos; omega
      have ha_lo_prev : 0 < ℓ_min.val → blkOff p_len T (ℓ_min.val - 1) < a := fun hi0 => by
        by_contra hle; push Not at hle
        let ℓp : Fin (4 * s) := ⟨ℓ_min.val - 1, by omega⟩
        have h1 : blkOff p_len T (ℓp.val + 1) ≤ b := by
          have heq : ℓp.val + 1 = ℓ_min.val := by dsimp only [ℓp]; omega
          rw [heq]; omega
        have hin := hfull_of_in ℓp hle h1; rw [hSf_eq, 𝒜] at hin; dsimp only [ℓp] at hin; omega
      have hb_hi_next : ℓ_max.val + 1 < 4 * s → b < blkOff p_len T (ℓ_max.val + 2) := fun hjn => by
        by_contra hge; push Not at hge
        let ℓn : Fin (4 * s) := ⟨ℓ_max.val + 1, hjn⟩
        have h1 : a ≤ blkOff p_len T ℓn.val := by
          have h2 := blkOff_mono p_len T (show ℓ_min.val + 1 ≤ ℓ_max.val + 1 by omega)
          dsimp only [ℓn]; omega
        have hin := hfull_of_in ℓn h1 (by dsimp only [ℓn]; exact hge); rw [hSf_eq, 𝒜] at hin; dsimp only [ℓn] at hin; omega
      have hnot_both : ¬(a ≤ p_len ∧ endD ≤ b) := fun ⟨ha0, hb1⟩ => by
        have h0_in : (⟨0, by omega⟩ : Fin (4 * s)) ∈ S_full :=
          hfull_of_in ⟨0, by omega⟩ (by rw [blkOff_zero]; exact ha0) (by dsimp only; rw [zero_add]; have := blkOff_mono p_len T (show 1 ≤ 4 * s by omega); omega)
        have hl_in : (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) ∈ S_full := by
          have h1 := blkOff_mono p_len T (𝔇 (4 * s - 1)); rw [blkOff_zero] at h1
          have heq : (4 * s - 1) + 1 = 4 * s := by omega
          exact hfull_of_in ⟨4 * s - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; rw [heq, ← hendD]; exact hb1)
        rw [hSf_eq, 𝒜] at h0_in hl_in; dsimp only at h0_in hl_in; exact hprop_ij ⟨by omega, by omega⟩
      by_cases ha_le_p : a ≤ p_len
      · have hb_lt_D : b < endD := by by_contra hge; exact hnot_both ⟨ha_le_p, by omega⟩
        have hi0 : ℓ_min.val = 0 := by
          have h0_in : (⟨0, by omega⟩ : Fin (4 * s)) ∈ S_full := by
            by_cases hj0 : ℓ_max.val = 0
            · have : ℓ_max = ⟨0, by omega⟩ := Fin.ext hj0; rw [← this]; exact hmax_mem
            · have hle2 := blkOff_mono p_len T (show 1 ≤ ℓ_max.val by omega)
              exact hfull_of_in ⟨0, by omega⟩ (by rw [blkOff_zero]; exact ha_le_p) (by dsimp only; rw [zero_add]; omega)
          rw [hSf_eq, 𝒜] at h0_in; dsimp only at h0_in; omega
        have hj_next : ℓ_max.val + 1 < 4 * s := by have := ℓ_max.isLt; omega
        have hnext_s : (blkSlice p_len T a b ⟨ℓ_max.val + 1, hj_next⟩).card < K :=
          hsmall_of_not ⟨ℓ_max.val + 1, hj_next⟩ (by rw [hSf_eq, 𝒜]; dsimp only; omega)
        exact Or.inr (Or.inr (Or.inl ⟨ℓ_max, hj_next, ha_le_p, hb_lt_D, hmax_full, hnext_s, hb_hi_next hj_next⟩))
      · by_cases hb_ge_D : endD ≤ b
        · push Not at ha_le_p
          have hj_last : ℓ_max.val = 4 * s - 1 := by
            have hl_in : (⟨4 * s - 1, by omega⟩ : Fin (4 * s)) ∈ S_full := by
              by_cases hil : ℓ_min.val = 4 * s - 1
              · have : ℓ_min = ⟨4 * s - 1, by omega⟩ := Fin.ext hil; rw [← this]; exact hmin_mem
              · have hle2 := blkOff_mono p_len T (show ℓ_min.val + 1 ≤ 4 * s - 1 by omega)
                have heq : (4 * s - 1) + 1 = 4 * s := by omega
                exact hfull_of_in ⟨4 * s - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; rw [heq, ← hendD]; exact hb_ge_D)
            rw [hSf_eq, 𝒜] at hl_in; dsimp only at hl_in; omega
          have hi_pos : 0 < ℓ_min.val := by omega
          have hprev_s : (blkSlice p_len T a b ⟨ℓ_min.val - 1, by omega⟩).card < K :=
            hsmall_of_not ⟨ℓ_min.val - 1, by omega⟩ (by rw [hSf_eq, 𝒜]; dsimp only; omega)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ℓ_min, hi_pos, ha_le_p, hb_ge_D, hmin_full, hprev_s, ha_lo_prev hi_pos⟩)))
        · push Not at ha_le_p hb_ge_D
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ℓ_min, ℓ_max, ha_le_p, hb_ge_D, hij, hprop_ij,
            hmin_full, hmax_full,
            fun ℓ hnot => hsmall_of_not ℓ (by rw [hSf_eq, 𝒜]; simpa using hnot),
            ha_lo_prev, hb_hi_next⟩)))



lemma exp_one_lt_three : 𝒪 1 < 3 := by
  linarith [𝖘]

lemma exp_two_lt_eight : 𝒪 2 < 8 := by
  have h1 : 𝒪 1 < (2.72 : ℝ) := by linarith [𝖘]
  have h2 : 𝒪 2 = 𝒪 1 * 𝒪 1 := by
    rw [← 𝔬]; norm_num
  have hpos : 0 < 𝒪 1 := 𝔔 1
  nlinarith

lemma exp_seven_lt_4000 : 𝒪 7 < 4000 := by
  have h1 : 𝒪 1 < 3 := exp_one_lt_three
  have h7 : 𝒪 7 = (𝒪 1) ^ 7 := by rw [← 𝔄]; norm_num
  rw [h7]
  have hpos : 0 ≤ 𝒪 1 := le_of_lt (𝔔 1)
  have hlt : (𝒪 1) ^ 7 < (3 : ℝ) ^ 7 := pow_lt_pow_left₀ h1 hpos (by norm_num)
  norm_num at hlt
  linarith

lemma card_le_one_of_log_lt {p a : ℕ} (hp : 2 ≤ p)
    (ha : (a : ℝ) ≤ 𝒪 ((1 / 1000000 : ℝ) * 𝔨 (𝔍 (p : ℝ)) (1 / 3 : ℝ)))
    (hlt : 𝔍 (p : ℝ) < (10 : ℝ) ^ 15) : a ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hL_nn : 0 ≤ 𝔍 (p : ℝ) := ļ hp1
  have hrpow_lt : 𝔨 (𝔍 (p : ℝ)) (1 / 3 : ℝ) < 100000 := by
    have h1 : (𝔍 (p : ℝ)) ^ (1 / 3 : ℝ) < ((10 : ℝ) ^ 15) ^ (1 / 3 : ℝ) := ĺ hL_nn hlt (by norm_num)
    have h2 : ((10 : ℝ) ^ 15) ^ (1 / 3 : ℝ) = 100000 := by
      have h15 : ((10 : ℝ) ^ 15) = (100000 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h15, ← 𝕦, ← 𝕻 (by norm_num)]
      norm_num
    change (𝔍 (p : ℝ)) ^ (1 / 3 : ℝ) < 100000
    linarith
  have hexp_lt : 𝒪 ((1 / 1000000 : ℝ) * 𝔨 (𝔍 (p : ℝ)) (1 / 3 : ℝ)) < 2 := by
    have harg : (1 / 1000000 : ℝ) * 𝔨 (𝔍 (p : ℝ)) (1 / 3 : ℝ) < 1 / 2 := by linarith
    have hlt1 : 𝒪 ((1 / 1000000 : ℝ) * 𝔨 (𝔍 (p : ℝ)) (1 / 3 : ℝ)) < 𝒪 (1 / 2) :=
      𝕱.mpr harg
    have hsq : 𝒪 (1 / 2) * 𝒪 (1 / 2) = 𝒪 1 := by
      rw [← 𝔬]; norm_num
    have h3 : 𝒪 1 < 3 := exp_one_lt_three
    have hpos : 0 < 𝒪 (1 / 2) := 𝔔 _
    have hhalf : 𝒪 (1 / 2) < 2 := by nlinarith
    linarith
  have ha_lt : (a : ℝ) < 2 := lt_of_le_of_lt ha hexp_lt
  have ha_nat : a < 2 := by exact_mod_cast ha_lt
  omega

lemma hundred_sq_le_exp {t : ℝ} (ht : 100000 ≤ t) : 100 * t ^ 2 ≤ 𝒪 (t / 100) := by
  have h1 : t / 1000 ≤ 𝒪 (t / 1000) := by linarith [𝕛 (t / 1000)]
  have h2 : (10 : ℝ) ≤ t / 1000 := by linarith
  have hpow : (t / 1000) ^ 10 ≤ 𝒪 (t / 100) := by
    have heq : 𝒪 (t / 100) = (𝒪 (t / 1000)) ^ 10 := by
      rw [← 𝔄]; ring_nf
    rw [heq]
    exact pow_le_pow_left₀ (by linarith) h1 10
  have h8 : (10 : ℝ) ^ 8 ≤ (t / 1000) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
  have h10 : 100 * t ^ 2 ≤ (t / 1000) ^ 10 := by
    have hsplit : (t / 1000) ^ 10 = (t / 1000) ^ 8 * (t / 1000) ^ 2 := by ring
    rw [hsplit]
    have hsq_nn : 0 ≤ (t / 1000) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right h8 hsq_nn
    have hsimp : (10 : ℝ) ^ 8 * (t / 1000) ^ 2 = 100 * t ^ 2 := by ring
    linarith
  linarith

lemma regime2_bounds_aux {p a m K : ℕ} {t : ℝ}
    (ht_ge : 100000 ≤ t) (hp_exp : 𝒪 (t ^ 3) = (p : ℝ))
    (ha_t : (a : ℝ) ≤ 𝒪 (t / 1000000))
    (hm_ge : 99999 ≤ m) (hm_lb : t ^ 2 / 2000 ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ t ^ 2 / 1000)
    (hK_ge : 50 ≤ K) (h3600 : 3600 * K ^ 2 ≤ m)
    (hK_lb : t / 6000 ≤ (K : ℝ)) (hK_ub : (K : ℝ) ≤ t / 1800) :
    (100 * (a + 1) * (400 * m + 2)) ^ (400 * m + 1) < p ∧
    400 * (a + 1) ^ 2 * (52 * m) ^ (2 * K) ≤ 8 ^ (m / 4) ∧
    2 * a ^ 2 < 4000 ^ K ∧
    4000 * K ≤ m / 2 := by
  have ha1_t : (a : ℝ) + 1 ≤ 2 * 𝒪 (t / 1000000) := by
    have h1 : (1 : ℝ) ≤ 𝒪 (t / 1000000) := Ļ (by linarith)
    linarith
  have hexp_100 : 100 * t ^ 2 ≤ 𝒪 (t / 100) := hundred_sq_le_exp ht_ge
  have hrect : (100 * (a + 1) * (400 * m + 2)) ^ (400 * m + 1) < p := by
    have hR : ((100 : ℝ) * ((a : ℝ) + 1) * (400 * (m : ℝ) + 2)) ^ (400 * m + 1) < (p : ℝ) := by
      have h400 : 400 * (m : ℝ) + 2 ≤ t ^ 2 := by nlinarith
      have h1 : (100 : ℝ) * ((a : ℝ) + 1) * (400 * (m : ℝ) + 2) ≤
          (100 * (2 * 𝒪 (t / 1000000))) * t ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha1_t (by norm_num)) h400 (by positivity) (by positivity)
      have h2 : (100 * (2 * 𝒪 (t / 1000000))) * t ^ 2 =
          2 * (100 * t ^ 2) * 𝒪 (t / 1000000) := by ring
      have h3 : 2 * (100 * t ^ 2) * 𝒪 (t / 1000000) ≤
          2 * 𝒪 (t / 100) * 𝒪 (t / 1000000) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_100 (by norm_num))
          (le_of_lt (𝔔 _))
      have h2e : (2 : ℝ) ≤ 𝒪 1 := by linarith [𝕛 (1 : ℝ)]
      have h4 : 2 * 𝒪 (t / 100) * 𝒪 (t / 1000000) ≤ 𝒪 1 * 𝒪 (t / 100) * 𝒪 (t / 1000000) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2e (le_of_lt (𝔔 _)))
          (le_of_lt (𝔔 _))
      have h5 : 𝒪 1 * 𝒪 (t / 100) * 𝒪 (t / 1000000) ≤ 𝒪 (t / 2) := by
        rw [← 𝔬, ← 𝔬]
        exact Ą.mpr (by linarith)
      have hbase : (100 : ℝ) * ((a : ℝ) + 1) * (400 * (m : ℝ) + 2) ≤ 𝒪 (t / 2) := by linarith
      have hpow : ((100 : ℝ) * ((a : ℝ) + 1) * (400 * (m : ℝ) + 2)) ^ (400 * m + 1) ≤
          (𝒪 (t / 2)) ^ (400 * m + 1) :=
        pow_le_pow_left₀ (by positivity) hbase _
      rw [← 𝔄] at hpow
      have hlt_exp : 𝒪 (((400 * m + 1 : ℕ) : ℝ) * (t / 2)) < 𝒪 (t ^ 3) := by
        apply 𝕱.mpr
        have h401 : ((400 * m + 1 : ℕ) : ℝ) ≤ t ^ 2 := by push_cast; nlinarith
        nlinarith
      linarith
    have hR' : (((100 * (a + 1) * (400 * m + 2)) ^ (400 * m + 1) : ℕ) : ℝ) < (p : ℝ) := by
      push_cast; exact hR
    exact_mod_cast hR'
  have htype1 : 400 * (a + 1) ^ 2 * (52 * m) ^ (2 * K) ≤ 8 ^ (m / 4) := by
    have hR : (400 : ℝ) * ((a : ℝ) + 1) ^ 2 * ((52 : ℝ) * (m : ℝ)) ^ (2 * K) ≤ (8 : ℝ) ^ (m / 4) := by
      have h52 : (52 : ℝ) * (m : ℝ) ≤ 𝒪 (t / 100) := by nlinarith
      have h52pow : ((52 : ℝ) * (m : ℝ)) ^ (2 * K) ≤ 𝒪 (((2 * K : ℕ) : ℝ) * (t / 100)) := by
        rw [𝔄]
        exact pow_le_pow_left₀ (by positivity) h52 _
      have ha2 : ((a : ℝ) + 1) ^ 2 ≤ 4 * 𝒪 (t / 500000) := by
        have hsq : ((a : ℝ) + 1) ^ 2 ≤ (2 * 𝒪 (t / 1000000)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ha1_t 2
        have heq : (2 * 𝒪 (t / 1000000)) ^ 2 = 4 * 𝒪 (t / 500000) := by
          rw [mul_pow, ← 𝔄]; norm_num; ring_nf
        linarith
      have h1600 : (1600 : ℝ) ≤ 𝒪 10 := by
        have h25 : (2.5 : ℝ) ≤ 𝒪 1 := by linarith [Ľ]
        have h10 : (2.5 : ℝ) ^ 10 ≤ (𝒪 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h25 10
        rw [← 𝔄] at h10
        norm_num at h10 ⊢
        linarith
      have h1 : (400 : ℝ) * ((a : ℝ) + 1) ^ 2 ≤ 𝒪 10 * 𝒪 (t / 500000) := by
        have h1a : (400 : ℝ) * ((a : ℝ) + 1) ^ 2 ≤ 1600 * 𝒪 (t / 500000) := by linarith
        have h1b : 1600 * 𝒪 (t / 500000) ≤ 𝒪 10 * 𝒪 (t / 500000) :=
          mul_le_mul_of_nonneg_right h1600 (le_of_lt (𝔔 _))
        linarith
      have hlhs : (400 : ℝ) * ((a : ℝ) + 1) ^ 2 * ((52 : ℝ) * (m : ℝ)) ^ (2 * K) ≤ 𝒪 (10 + t / 500000 + ((2 * K : ℕ) : ℝ) * (t / 100)) := by
        rw [𝔬, 𝔬]
        exact mul_le_mul h1 h52pow (by positivity) (by positivity)
      have hrhs : 𝒪 (2 * ((m / 4 : ℕ) : ℝ)) ≤ (8 : ℝ) ^ (m / 4) := by
        have h28 : 𝒪 2 ≤ 8 := le_of_lt exp_two_lt_eight
        have hpow := pow_le_pow_left₀ (le_of_lt (𝔔 2)) h28 (m / 4)
        rw [← 𝔄] at hpow
        simpa [mul_comm] using hpow
      have hm4 : (m : ℝ) / 4 - 1 ≤ ((m / 4 : ℕ) : ℝ) := by
        have hdiv : m ≤ 4 * (m / 4) + 3 := by omega
        have hdivR : (m : ℝ) ≤ 4 * ((m / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
        linarith
      have hexp_cmp : 10 + t / 500000 + ((2 * K : ℕ) : ℝ) * (t / 100) ≤ 2 * ((m / 4 : ℕ) : ℝ) := by
        have hK2 : ((2 * K : ℕ) : ℝ) ≤ t / 900 := by push_cast; linarith
        have hprod : ((2 * K : ℕ) : ℝ) * (t / 100) ≤ t ^ 2 / 90000 := by nlinarith
        nlinarith
      exact le_trans hlhs (le_trans (Ą.mpr hexp_cmp) hrhs)
    have hR' : ((400 * (a + 1) ^ 2 * (52 * m) ^ (2 * K) : ℕ) : ℝ) ≤ ((8 ^ (m / 4) : ℕ) : ℝ) := by
      push_cast; exact hR
    exact_mod_cast hR'
  have htype2 : 2 * a ^ 2 < 4000 ^ K := by
    have hR : (2 : ℝ) * (a : ℝ) ^ 2 < (4000 : ℝ) ^ K := by
      have ha2 : (a : ℝ) ^ 2 ≤ 𝒪 (t / 500000) := by
        have hsq : (a : ℝ) ^ 2 ≤ (𝒪 (t / 1000000)) ^ 2 := pow_le_pow_left₀ (by positivity) ha_t 2
        have heq : (𝒪 (t / 1000000)) ^ 2 = 𝒪 (t / 500000) := by
          rw [← 𝔄]; ring_nf
        linarith
      have h2e : (2 : ℝ) ≤ 𝒪 1 := by linarith [𝕛 (1 : ℝ)]
      have hlhs : 2 * (a : ℝ) ^ 2 ≤ 𝒪 (1 + t / 500000) := by
        rw [𝔬]
        exact mul_le_mul h2e ha2 (by positivity) (le_of_lt (𝔔 1))
      have h7K : 𝒪 (1 + t / 500000) < 𝒪 (7 * (K : ℝ)) := by
        apply 𝕱.mpr; linarith
      have hrhs : 𝒪 (7 * (K : ℝ)) < (4000 : ℝ) ^ K := by
        have h1 : 𝒪 7 < 4000 := exp_seven_lt_4000
        have hpow : (𝒪 7) ^ K < (4000 : ℝ) ^ K :=
          pow_lt_pow_left₀ h1 (le_of_lt (𝔔 7)) (by omega)
        rw [← 𝔄] at hpow
        simpa [mul_comm] using hpow
      linarith
    have hR' : ((2 * a ^ 2 : ℕ) : ℝ) < ((4000 ^ K : ℕ) : ℝ) := by push_cast; exact hR
    exact_mod_cast hR'
  have h4000K : 4000 * K ≤ m / 2 := by
    have h1 : 3600 * K * K ≤ m := by simpa [sq, mul_assoc] using h3600
    have h2 : 180000 * K ≤ 3600 * K * K := by nlinarith
    omega
  exact ⟨hrect, htype1, htype2, h4000K⟩

lemma regime2_bounds {p a : ℕ} (hp : 2 ≤ p)
    (ha : (a : ℝ) ≤ 𝒪 ((1 / 1000000 : ℝ) * 𝔨 (𝔍 (p : ℝ)) (1 / 3 : ℝ)))
    (hge : (10 : ℝ) ^ 15 ≤ 𝔍 (p : ℝ)) :
    let m := 𝕭 (𝔨 (𝔍 (p : ℝ)) (2 / 3 : ℝ) / 1000)
    let K := 𝕭 (𝕇 (m : ℝ) / 60)
    99999 ≤ m ∧
    50 ≤ K ∧
    3600 * K ^ 2 ≤ m ∧
    (100 * (a + 1) * (400 * m + 2)) ^ (400 * m + 1) < p ∧
    400 * (a + 1) ^ 2 * (52 * m) ^ (2 * K) ≤ 8 ^ (m / 4) ∧
    2 * a ^ 2 < 4000 ^ K ∧
    4000 * K ≤ m / 2 := by
  intro m K
  let L : ℝ := 𝔍 (p : ℝ)
  let t : ℝ := L ^ (1 / 3 : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have ht_nn : 0 ≤ t := Ĺ (le_of_lt hL_pos) _
  have ht3 : t ^ 3 = L := by
    dsimp only [t]
    rw [← 𝕦, ← 𝕻 (le_of_lt hL_pos)]
    norm_num
  have ht2 : 𝔨 L (2 / 3 : ℝ) = t ^ 2 := by
    change L ^ (2 / 3 : ℝ) = (L ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
    rw [← 𝕦, ← 𝕻 (le_of_lt hL_pos)]
    norm_num
  have ht_ge : 100000 ≤ t := by
    by_contra hlt; push Not at hlt
    have hpow : t ^ 3 < (100000 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt ht_nn (by norm_num)
    have h15 : (100000 : ℝ) ^ 3 = (10 : ℝ) ^ 15 := by norm_num
    linarith
  have hm_eq : m = 𝕭 (t ^ 2 / 1000) := by dsimp only [m]; rw [← ht2]
  have hm_le : (m : ℝ) ≤ t ^ 2 / 1000 := by
    rw [hm_eq]; exact Č (by positivity)
  have hm_gt : t ^ 2 / 1000 - 1 < (m : ℝ) := by
    rw [hm_eq]; exact 𝖒 _
  have hm_ge : 99999 ≤ m := by
    rw [hm_eq]; exact 𝖊 (by nlinarith)
  have hm_big : 9000000 ≤ m := by
    rw [hm_eq]; exact 𝖊 (by nlinarith)
  have hm_big_real : (9000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
  have hm_lb : t ^ 2 / 2000 ≤ (m : ℝ) := by nlinarith
  have hsqrt_ge : 3000 ≤ 𝕇 (m : ℝ) := by
    rw [ĉ (by norm_num) (by positivity)]
    linarith
  have hsqrt_le : 𝕇 (m : ℝ) ≤ t / 30 := by
    rw [ķ (by linarith)]
    nlinarith
  have hsqrt_lb : t / 50 ≤ 𝕇 (m : ℝ) := by
    rw [ĉ (by linarith) (by positivity)]
    nlinarith
  have hK_le : (K : ℝ) ≤ 𝕇 (m : ℝ) / 60 := by
    dsimp only [K]; exact Č (by positivity)
  have hK_gt : 𝕇 (m : ℝ) / 60 - 1 < (K : ℝ) := by
    dsimp only [K]; exact 𝖒 _
  have hK_ge : 50 ≤ K := by
    dsimp only [K]; exact 𝖊 (by linarith)
  have hK_ub : (K : ℝ) ≤ t / 1800 := by linarith
  have hK_lb : t / 6000 ≤ (K : ℝ) := by linarith
  have h3600 : 3600 * K ^ 2 ≤ m := by
    have h1 : (60 * (K : ℝ)) ^ 2 ≤ (𝕇 (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [ĸ (by positivity)] at h1
    have h2 : ((3600 * K ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; nlinarith
    exact_mod_cast h2
  have ha_t : (a : ℝ) ≤ 𝒪 (t / 1000000) := by
    convert ha using 2; dsimp only [t, L]; change L ^ (1 / 3 : ℝ) / 1000000 = 1 / 1000000 * L ^ (1 / 3 : ℝ); ring
  have hp_exp : 𝒪 (t ^ 3) = (p : ℝ) := by
    rw [ht3]; exact ľ (by exact_mod_cast (show 0 < p by omega))
  obtain ⟨hrect, htype1, htype2, h4000K⟩ :=
    regime2_bounds_aux ht_ge hp_exp ha_t hm_ge hm_lb hm_le hK_ge h3600 hK_lb hK_ub
  exact ⟨hm_ge, hK_ge, h3600, hrect, htype1, htype2, h4000K⟩




lemma isSequencing_regime2 {k : ℕ} (hk : 2 ≤ k) (A : Finset (ZMod k))
    (h0 : (0 : ZMod k) ∉ A) (hAne : A.Nonempty)
    (hcard : (A.card : ℝ) ≤ 𝒪 ((1 / 1000000 : ℝ) * 𝔨 (𝔍 (k.minFac : ℝ)) (1 / 3 : ℝ)))
    (hlog : (10 : ℝ) ^ 15 ≤ 𝔍 (k.minFac : ℝ)) :
    IsSequencing A := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hp_ge : 2 ≤ k.minFac := Nat.Prime.two_le (𝕏 (by omega))
  let m := 𝕭 (𝔨 (𝔍 (k.minFac : ℝ)) (2 / 3 : ℝ) / 1000)
  let K := 𝕭 (𝕇 (m : ℝ) / 60)
  obtain ⟨hm, hK, h3600, hrect, htype1, htype2, h4000K⟩ := regime2_bounds hp_ge hcard hlog
  have h4K2 : 4 * K ^ 2 ≤ m / 2 := by dsimp only [m, K]; omega
  rcases structure_theorem hk (by omega : 100 ≤ m) A h0 hAne hrect with hB1 | hB2
  · obtain ⟨u, hu⟩ := hB1
    let A' := A.image fun y => (u : ZMod k) * y
    have hu_inj : 𝓀 (fun y : ZMod k => (u : ZMod k) * y) := fun x y hxy => by
      simpa [← mul_assoc] using congrArg (fun z => ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * z) hxy
    have hA'_card : A'.card = A.card := 𝒦 A hu_inj
    have h0' : (0 : ZMod k) ∉ A' := by
      intro hm0
      rcases 𝒠.mp hm0 with ⟨y, hy, hy0⟩
      have hyz : y = 0 := hu_inj (by simpa using hy0)
      exact h0 (hyz ▸ hy)
    exact isSequencing_of_smul_unit A u
      (isSequencing_of_rectified hk A' h0' (by rw [hA'_card]; exact hu) greedy_zero_delta)
  · obtain ⟨u, P, N, D_list, hpw_D, hPN_disj, hPN_D_disj, hcov_D, hD_len, hD_blks,
      ⟨hD_ne, hD_head_c, hD_last_c, hδ_not_fl, hδ_diss_fl⟩,
      hP_bd, hN_bd, hδ_pos, hδ_lt, hδ_notN, hδ_notSumN⟩ := hB2
    let A' := A.image fun y => (u : ZMod k) * y
    have hcov_D' : P ∪ N ∪ listUnion D_list = A' := hcov_D
    have hu_inj : 𝓀 (fun y : ZMod k => (u : ZMod k) * y) := fun x y hxy => by
      simpa [← mul_assoc] using congrArg (fun z => ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * z) hxy
    have hA'_card : A'.card = A.card := 𝒦 A hu_inj
    let s := D_list.length
    have hs : 3 ≤ s := hD_len
    let D : Fin s → Finset (ZMod k) := fun j => D_list[j.val]'j.isLt
    let δ : ZMod k := ∑ x ∈ listUnion D_list, x
    have hD0_eq : D ⟨0, by omega⟩ = D_list.head hD_ne := (ł hD_ne).symm
    have hDl_eq : D ⟨s - 1, by omega⟩ = D_list.getLast hD_ne := (Ń hD_ne).symm
    have hD_diss : ∀ j : Fin s, IsDissociated (D j) := fun j => (hD_blks (D j) (𝒽 j.isLt)).1
    have hD_bounds : ∀ j : Fin s, 2 * m ≤ (D j).card ∧ (D j).card ≤ 200 * m := fun j =>
      (hD_blks (D j) (𝒽 j.isLt)).2
    have hD_first : (D ⟨0, by omega⟩).card = 2 * m := by rw [hD0_eq]; exact hD_head_c
    have hD_last : (D ⟨s - 1, by omega⟩).card = 2 * m := by rw [hDl_eq]; exact hD_last_c
    have hD_pw : Pairwise fun j₁ j₂ : Fin s => Disjoint (D j₁) (D j₂) := by
      have hpw' := 𝔒.mp hpw_D
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hpw' j₁.val j₂.val j₁.isLt j₂.isLt hlt
      · exact (hpw' j₂.val j₁.val j₂.isLt j₁.isLt hgt).symm
    have hD0_disj_Dl : Disjoint (D ⟨0, by omega⟩) (D ⟨s - 1, by omega⟩) :=
      hD_pw (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have hlu_eq : listUnion D_list = (𝒝 : Finset (Fin s)).biUnion D := by
      ext x; rw [mem_listUnion, 𝓇]
      constructor
      · rintro ⟨B, hB, hxB⟩
        obtain ⟨idx, hidx, rfl⟩ := 𝔖.mp hB
        exact ⟨⟨idx, hidx⟩, 𝒞 _, hxB⟩
      · rintro ⟨j, _, hx⟩; exact ⟨D j, 𝒽 j.isLt, hx⟩
    have h4s_le : 4 * s ≤ A.card + 1 := by
      have hsub : (𝒝 : Finset (Fin s)).biUnion D ⊆ A' := by
        rw [← hlu_eq, ← hcov_D']; exact 𝓔
      have h1 : ((𝒝 : Finset (Fin s)).biUnion D).card ≤ A.card := by
        rw [← hA'_card]; exact 𝒤 hsub
      have h2 : ∑ j : Fin s, (D j).card = ((𝒝 : Finset (Fin s)).biUnion D).card :=
        (𝕃 fun a _ b _ hne => hD_pw hne).symm
      have h3 : s * (2 * m) ≤ ∑ j : Fin s, (D j).card := by
        calc s * (2 * m) = ∑ _j : Fin s, (2 * m) := by rw [𝓅, 𝓊, 𝓉, smul_eq_mul]
          _ ≤ ∑ j : Fin s, (D j).card := 𝒺 fun j _ => (hD_bounds j).1
      have h4 : 4 * s ≤ s * (2 * m) := by
        calc 4 * s = s * 4 := mul_comm _ _
          _ ≤ s * (2 * m) := 𝒨 s (by omega)
      omega
    have hci_inj : 𝓀 (centerInt k) := fun x y hxy => by
      rw [← centerInt_cast k x, ← centerInt_cast k y, hxy]
    let D0 := D ⟨0, by omega⟩
    let Dl := D ⟨s - 1, by omega⟩
    let Yp (r : Fin K) : Finset ℤ :=
      ((D0.powersetCard (r.val + 1)).image fun S => centerInt k (-(∑ x ∈ S, x))) ∪
      ((Dl.powersetCard (r.val + 1)).image fun S => centerInt k ((∑ x ∈ S, x) - δ))
    let Ym (r : Fin K) : Finset ℤ :=
      ((D0.powersetCard (r.val + 1)).image fun S => centerInt k ((∑ x ∈ S, x) - δ)) ∪
      ((Dl.powersetCard (r.val + 1)).image fun S => centerInt k (-(∑ x ∈ S, x)))
    have hYp_card : ∀ r : Fin K, (Yp r).card ≤ 2 * (2 * m).choose (r.val + 1) := fun r => by
      calc (Yp r).card
          ≤ ((D0.powersetCard (r.val + 1)).image fun S => centerInt k (-(∑ x ∈ S, x))).card +
            ((Dl.powersetCard (r.val + 1)).image fun S => centerInt k ((∑ x ∈ S, x) - δ)).card := 𝓈 _ _
        _ ≤ (D0.powersetCard (r.val + 1)).card + (Dl.powersetCard (r.val + 1)).card := 𝕚 𝒷 𝒷
        _ = (2 * m).choose (r.val + 1) + (2 * m).choose (r.val + 1) := by
              rw [𝔤, 𝔤, hD_first, hD_last]
        _ = 2 * (2 * m).choose (r.val + 1) := by ring
    have hYm_card : ∀ r : Fin K, (Ym r).card ≤ 2 * (2 * m).choose (r.val + 1) := fun r => by
      calc (Ym r).card
          ≤ ((D0.powersetCard (r.val + 1)).image fun S => centerInt k ((∑ x ∈ S, x) - δ)).card +
            ((Dl.powersetCard (r.val + 1)).image fun S => centerInt k (-(∑ x ∈ S, x))).card := 𝓈 _ _
        _ ≤ (D0.powersetCard (r.val + 1)).card + (Dl.powersetCard (r.val + 1)).card := 𝕚 𝒷 𝒷
        _ = (2 * m).choose (r.val + 1) + (2 * m).choose (r.val + 1) := by
              rw [𝔤, 𝔤, hD_first, hD_last]
        _ = 2 * (2 * m).choose (r.val + 1) := by ring
    let PZ := P.image (centerInt k)
    let NZ := N.image (centerInt k)
    have hPZ_pos : ∀ z ∈ PZ, 0 < z := fun z hz => by
      rcases 𝒠.mp hz with ⟨x, hx, rfl⟩; exact (hP_bd x hx).1
    have hNZ_neg : ∀ z ∈ NZ, z < 0 := fun z hz => by
      rcases 𝒠.mp hz with ⟨y, hy, rfl⟩; exact (hN_bd y hy).1
    have hδ_notNZ : ∀ z ∈ NZ, centerInt k δ ≠ -z := fun z hz => by
      rcases 𝒠.mp hz with ⟨y, hy, rfl⟩; exact hδ_notN y hy
    have hδ_notSumNZ : PZ.Nonempty → centerInt k δ ≠ -(∑ z ∈ NZ, z) := fun hPne => by
      have hPne' : P.Nonempty := by rcases hPne with ⟨z, hz⟩; rcases 𝒠.mp hz with ⟨x, hx, _⟩; exact ⟨x, hx⟩
      rw [𝓑 (fun a _ b _ e => hci_inj e)]
      exact hδ_notSumN hPne'
    obtain ⟨p, n, hp_nd, hp_fs, hn_nd, hn_fs, hvalid_pn, havoid_p, havoid_n⟩ :=
      greedy_pos_delta Yp Ym PZ NZ (centerInt k δ) hPZ_pos hNZ_neg hδ_pos hδ_notNZ hδ_notSumNZ
    have hp_pos : ∀ z ∈ p, 0 < z := fun z hz => hPZ_pos z (hp_fs ▸ 𝒬.mpr hz)
    have hn_neg : ∀ z ∈ n, z < 0 := fun z hz => hNZ_neg z (hn_fs ▸ 𝒬.mpr hz)
    have hp_cast : p.toFinset.image (𝕎 : ℤ → ZMod k) = P := by
      rw [hp_fs]; dsimp only [PZ]; ext x; simp only [𝒠]
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩; rw [centerInt_cast]; exact hw
      · intro hx; exact ⟨centerInt k x, ⟨x, hx, rfl⟩, centerInt_cast k x⟩
    have hn_cast : n.toFinset.image (𝕎 : ℤ → ZMod k) = N := by
      rw [hn_fs]; dsimp only [NZ]; ext x; simp only [𝒠]
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩; rw [centerInt_cast]; exact hw
      · intro hx; exact ⟨centerInt k x, ⟨x, hx, rfl⟩, centerInt_cast k x⟩
    have hp_inj : 𝔪 (𝕎 : ℤ → ZMod k) (p.toFinset : Set ℤ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      rw [𝒳, hp_fs] at hz₁ hz₂
      rcases 𝒠.mp hz₁ with ⟨x₁, _, rfl⟩
      rcases 𝒠.mp hz₂ with ⟨x₂, _, rfl⟩
      rw [centerInt_cast, centerInt_cast] at heq; rw [heq]
    have hn_inj : 𝔪 (𝕎 : ℤ → ZMod k) (n.toFinset : Set ℤ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      rw [𝒳, hn_fs] at hz₁ hz₂
      rcases 𝒠.mp hz₁ with ⟨x₁, _, rfl⟩
      rcases 𝒠.mp hz₂ with ⟨x₂, _, rfl⟩
      rw [centerInt_cast, centerInt_cast] at heq; rw [heq]
    have hplen_le : p.length ≤ A.card := by
      have h1 : p.length = P.card := by
        rw [← hp_cast, 𝓁 hp_inj, 𝒲 hp_nd]
      have hsub : P ⊆ A' := by rw [← hcov_D']; exact Subset.trans 𝒻 𝒻
      rw [h1, ← hA'_card]; exact 𝒤 hsub
    have hnlen_le : n.length ≤ A.card := by
      have h1 : n.length = N.card := by
        rw [← hn_cast, 𝓁 hn_inj, 𝒲 hn_nd]
      have hsub : N ⊆ A' := by rw [← hcov_D']; exact Subset.trans 𝓔 𝒻
      rw [h1, ← hA'_card]; exact 𝒤 hsub
    have hp_sum_lt : 100 * p.sum < (k : ℤ) := by
      have hsp : p.sum = ∑ z ∈ p.toFinset, z := by
        have h := 𝓶 (f := id) hp_nd
        simpa using h.symm
      have hsum_eq : p.sum = ∑ x ∈ P, centerInt k x := by
        rw [hsp, hp_fs, 𝓑 (fun a _ b _ e => hci_inj e)]
      have hmul : (∑ x ∈ P, centerInt k x) * (100 * (A.card + 1 : ℤ)) ≤ (P.card : ℤ) * (k : ℤ) := by
        rw [𝓜]
        calc ∑ x ∈ P, centerInt k x * (100 * (A.card + 1 : ℤ))
            ≤ ∑ _x ∈ P, (k : ℤ) := 𝒺 fun x hx => (hP_bd x hx).2
          _ = (P.card : ℤ) * (k : ℤ) := by rw [𝓅, nsmul_eq_mul]
      have hP_le : P.card ≤ A.card := by
        have hsub : P ⊆ A' := by rw [← hcov_D']; exact Subset.trans 𝒻 𝒻
        rw [← hA'_card]; exact 𝒤 hsub
      have hPk_lt : (P.card : ℤ) * (k : ℤ) < ((A.card + 1 : ℕ) : ℤ) * (k : ℤ) := by
        have h1 : (P.card : ℤ) < ((A.card + 1 : ℕ) : ℤ) := by exact_mod_cast (show P.card < A.card + 1 by omega)
        exact mul_lt_mul_of_pos_right h1 (by exact_mod_cast (show 0 < k by omega))
      have hlt2 : (100 * p.sum) * (A.card + 1 : ℤ) < (k : ℤ) * (A.card + 1 : ℤ) := by
        rw [hsum_eq]; push_cast at hPk_lt; linarith
      exact lt_of_mul_lt_mul_right hlt2 (by omega)
    have hn_sum_lt : 100 * (-n.sum) < (k : ℤ) := by
      have hsn : n.sum = ∑ z ∈ n.toFinset, z := by
        have h := 𝓶 (f := id) hn_nd
        simpa using h.symm
      have hsum_eq : -n.sum = ∑ y ∈ N, -centerInt k y := by
        rw [hsn, hn_fs, 𝓑 (fun a _ b _ e => hci_inj e), ← 𝔈]
      have hmul : (∑ y ∈ N, -centerInt k y) * (100 * (A.card + 1 : ℤ)) ≤ (N.card : ℤ) * (k : ℤ) := by
        rw [𝓜]
        calc ∑ y ∈ N, (-centerInt k y) * (100 * (A.card + 1 : ℤ))
            ≤ ∑ _y ∈ N, (k : ℤ) := 𝒺 fun y hy => (hN_bd y hy).2
          _ = (N.card : ℤ) * (k : ℤ) := by rw [𝓅, nsmul_eq_mul]
      have hN_le : N.card ≤ A.card := by
        have hsub : N ⊆ A' := by rw [← hcov_D']; exact Subset.trans 𝓔 𝒻
        rw [← hA'_card]; exact 𝒤 hsub
      have hNk_lt : (N.card : ℤ) * (k : ℤ) < ((A.card + 1 : ℕ) : ℤ) * (k : ℤ) := by
        have h1 : (N.card : ℤ) < ((A.card + 1 : ℕ) : ℤ) := by exact_mod_cast (show N.card < A.card + 1 by omega)
        exact mul_lt_mul_of_pos_right h1 (by exact_mod_cast (show 0 < k by omega))
      have hlt2 : (100 * (-n.sum)) * (A.card + 1 : ℤ) < (k : ℤ) * (A.card + 1 : ℤ) := by
        rw [hsum_eq]; push_cast at hNk_lt; linarith
      exact lt_of_mul_lt_mul_right hlt2 (by omega)
    let IS_p : Finset ℤ := (𝒱 (p.length + 1)).image fun u => (p.take u).sum
    let IS_n : Finset ℤ := (𝒱 (n.length + 1)).image fun v => (n.take v).sum
    have hISp_mem : ∀ u ≤ p.length, (p.take u).sum ∈ IS_p := fun u hu => 𝒰 _ (𝒣.mpr (by omega))
    have hISn_mem : ∀ v ≤ n.length, (n.take v).sum ∈ IS_n := fun v hv => 𝒰 _ (𝒣.mpr (by omega))
    have hISp_le : IS_p.card ≤ A.card + 1 :=
      le_trans 𝒷 (by rw [𝓠]; omega)
    have hISn_le : IS_n.card ≤ A.card + 1 :=
      le_trans 𝒷 (by rw [𝓠]; omega)
    have hYp_avoid : ∀ (r : Fin K) (L : ℕ), 0 < L →
        (IS_p ∩ Yp r).card ≤ (Yp r).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < r), (Yp i).card := by
      intro r L hL
      have hsub : IS_p ∩ Yp r ⊆ ((𝒱 (p.length + 1)).filter fun a => (p.take a).sum ∈ Yp r).image
          (fun a => (p.take a).sum) := by
        intro z hz
        rcases 𝔁.mp hz with ⟨hz1, hz2⟩
        rcases 𝒠.mp hz1 with ⟨a, ha, rfl⟩
        exact 𝒰 _ (𝒜.mpr ⟨ha, hz2⟩)
      exact le_trans (le_trans (𝒤 hsub) 𝒷) (havoid_p r L hL)
    have hYm_avoid : ∀ (r : Fin K) (L : ℕ), 0 < L →
        (IS_n ∩ Ym r).card ≤ (Ym r).card / L + L + 3 + 4 * ∑ i ∈ 𝒝.filter (· < r), (Ym i).card := by
      intro r L hL
      have hsub : IS_n ∩ Ym r ⊆ ((𝒱 (n.length + 1)).filter fun b => (n.take b).sum ∈ Ym r).image
          (fun b => (n.take b).sum) := by
        intro z hz
        rcases 𝔁.mp hz with ⟨hz1, hz2⟩
        rcases 𝒠.mp hz1 with ⟨b, hb, rfl⟩
        exact 𝒰 _ (𝒜.mpr ⟨hb, hz2⟩)
      exact le_trans (le_trans (𝒤 hsub) 𝒷) (havoid_n r L hL)
    have hK_le_2m : K ≤ 2 * m := by
      have hKsq : K ≤ K ^ 2 := by rw [sq]; exact 𝕵 K
      omega
    have hbad_first : 16 * (𝒝.filter fun σ : Fin (D ⟨0, by omega⟩).card ≃ D ⟨0, by omega⟩ =>
        ∃ r : Fin K,
          centerInt k (-(∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨0, by omega⟩).card => t.val < r.val + 1), (σ t).val)) ∈ IS_p ∨
          centerInt k ((∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨0, by omega⟩).card => t.val < r.val + 1), (σ t).val) - δ) ∈ IS_n).card ≤
        (D ⟨0, by omega⟩).card.factorial := by
      let idx0 (r : Fin K) : Finset (Fin (2 * m)) := 𝒝.filter fun t : Fin (2 * m) => t.val < r.val + 1
      have hidx0_c : ∀ r : Fin K, (idx0 r).card = r.val + 1 := fun r => by
        have hbij : (idx0 r).card = (𝒱 (r.val + 1)).card := by
          refine 𝓨 (fun t _ => t.val) (fun t ht => 𝒣.mpr (𝒜.mp ht).2)
            (fun a _ b _ e => Fin.ext e) (fun x hx => ⟨⟨x, by have := 𝒣.mp hx; have := r.isLt; omega⟩,
              by simp only [idx0, 𝒜, 𝒞, true_and]; exact 𝒣.mp hx, rfl⟩)
        rw [hbij, 𝓠]
      have h25 := lemma_2_5_bad_count hk hm hK h3600 D0 hD_first (hD_diss ⟨0, by omega⟩).subsetSum_inj
        (fun h1 h2 => choose_le_choose_middle h1 h2)
        (fun I x => card_equiv_subsetSum_eq_le D0 hD_first (hD_diss ⟨0, by omega⟩).subsetSum_inj I x)
        (centerInt k) hci_inj idx0 hidx0_c (-·) (· - δ) neg_injective (sub_left_injective)
        IS_p IS_n Yp Ym hYp_card hYm_card
        (fun r S hS hSc => 𝒩 _ (𝒰 _ (𝔧.mpr ⟨hS, hSc⟩)))
        (fun r S hS hSc => 𝒩 _ (𝒰 _ (𝔧.mpr ⟨hS, hSc⟩)))
        hYp_avoid hYm_avoid
      let e0 := finCongr hD_first
      have hcard_eq : (𝒝.filter fun σ : Fin D0.card ≃ D0 =>
          ∃ r : Fin K,
            centerInt k (-(∑ t ∈ 𝒝.filter (fun t : Fin D0.card => t.val < r.val + 1), (σ t).val)) ∈ IS_p ∨
            centerInt k ((∑ t ∈ 𝒝.filter (fun t : Fin D0.card => t.val < r.val + 1), (σ t).val) - δ) ∈ IS_n).card =
          (𝒝.filter fun σ : Fin (2 * m) ≃ D0 =>
            ∃ r : Fin K, centerInt k (-(∑ i ∈ idx0 r, (σ i).val)) ∈ IS_p ∨
                         centerInt k ((∑ i ∈ idx0 r, (σ i).val) - δ) ∈ IS_n).card := by
        refine 𝓨 (fun σ _ => e0.symm.trans σ) ?_ (fun a _ b _ h => by
          ext i; have := congrArg (fun f => f (e0 i)) h; simpa using this) ?_
        · intro σ hσ
          rw [𝒜] at hσ ⊢
          refine ⟨𝒞 _, ?_⟩
          rcases hσ.2 with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have hsum : ∑ i ∈ idx0 r, ((e0.symm.trans σ) i).val =
              ∑ t ∈ 𝒝.filter (fun t : Fin D0.card => t.val < r.val + 1), (σ t).val := by
            refine 𝓏 (fun i _ => e0.symm i) (fun i hi => by
              simp only [idx0, 𝒜, 𝒞, true_and] at hi ⊢; exact hi)
              (fun a _ b _ h => e0.symm.injective h)
              (fun t ht => ⟨e0 t, by simp only [idx0, 𝒜, 𝒞, true_and] at ht ⊢; exact ht, by simp⟩)
              (fun _ _ => rfl)
          rw [hsum]; exact hr
        · intro σ hσ
          rw [𝒜] at hσ
          refine ⟨e0.trans σ, 𝒜.mpr ⟨𝒞 _, ?_⟩, by ext i; simp⟩
          rcases hσ.2 with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have hsum : ∑ t ∈ 𝒝.filter (fun t : Fin D0.card => t.val < r.val + 1), ((e0.trans σ) t).val =
              ∑ i ∈ idx0 r, (σ i).val := by
            refine 𝓏 (fun t _ => e0 t) (fun t ht => by
              simp only [idx0, 𝒜, 𝒞, true_and] at ht ⊢; exact ht)
              (fun a _ b _ h => e0.injective h)
              (fun i hi => ⟨e0.symm i, by simp only [idx0, 𝒜, 𝒞, true_and] at hi ⊢; exact hi, by simp⟩)
              (fun _ _ => rfl)
          rw [hsum]; exact hr
      rw [hcard_eq, hD_first]; exact h25
    have hbad_last : 16 * (𝒝.filter fun σ : Fin (D ⟨s - 1, by omega⟩).card ≃ D ⟨s - 1, by omega⟩ =>
        ∃ r : Fin K,
          centerInt k ((∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨s - 1, by omega⟩).card => (D ⟨s - 1, by omega⟩).card - (r.val + 1) ≤ t.val), (σ t).val) - δ) ∈ IS_p ∨
          centerInt k (-(∑ t ∈ 𝒝.filter (fun t : Fin (D ⟨s - 1, by omega⟩).card => (D ⟨s - 1, by omega⟩).card - (r.val + 1) ≤ t.val), (σ t).val)) ∈ IS_n).card ≤
        (D ⟨s - 1, by omega⟩).card.factorial := by
      let idxl (r : Fin K) : Finset (Fin (2 * m)) := 𝒝.filter fun t : Fin (2 * m) => 2 * m - (r.val + 1) ≤ t.val
      have hidxl_c : ∀ r : Fin K, (idxl r).card = r.val + 1 := fun r => by
        have hbij : (idxl r).card = (𝒱 (r.val + 1)).card := by
          refine 𝓨 (fun t _ => t.val - (2 * m - (r.val + 1)))
            (fun t ht => by have := (𝒜.mp ht).2; have := t.isLt; exact 𝒣.mpr (by omega))
            (fun a ha b hb e => by have := (𝒜.mp ha).2; have := (𝒜.mp hb).2; exact Fin.ext (by omega))
            (fun x hx => by
              have hxr := 𝒣.mp hx; have := r.isLt
              exact ⟨⟨2 * m - (r.val + 1) + x, by omega⟩,
                by simp only [idxl, 𝒜, 𝒞, true_and]; omega, by dsimp only; omega⟩)
        rw [hbij, 𝓠]
      have h25 := lemma_2_5_bad_count hk hm hK h3600 Dl hD_last (hD_diss ⟨s - 1, by omega⟩).subsetSum_inj
        (fun h1 h2 => choose_le_choose_middle h1 h2)
        (fun I x => card_equiv_subsetSum_eq_le Dl hD_last (hD_diss ⟨s - 1, by omega⟩).subsetSum_inj I x)
        (centerInt k) hci_inj idxl hidxl_c (· - δ) (-·) (sub_left_injective) neg_injective
        IS_p IS_n Yp Ym hYp_card hYm_card
        (fun r S hS hSc => 𝒶 _ (𝒰 _ (𝔧.mpr ⟨hS, hSc⟩)))
        (fun r S hS hSc => 𝒶 _ (𝒰 _ (𝔧.mpr ⟨hS, hSc⟩)))
        hYp_avoid hYm_avoid
      let el := finCongr hD_last
      have hcard_eq : (𝒝.filter fun σ : Fin Dl.card ≃ Dl =>
          ∃ r : Fin K,
            centerInt k ((∑ t ∈ 𝒝.filter (fun t : Fin Dl.card => Dl.card - (r.val + 1) ≤ t.val), (σ t).val) - δ) ∈ IS_p ∨
            centerInt k (-(∑ t ∈ 𝒝.filter (fun t : Fin Dl.card => Dl.card - (r.val + 1) ≤ t.val), (σ t).val)) ∈ IS_n).card =
          (𝒝.filter fun σ : Fin (2 * m) ≃ Dl =>
            ∃ r : Fin K, centerInt k ((∑ i ∈ idxl r, (σ i).val) - δ) ∈ IS_p ∨
                         centerInt k (-(∑ i ∈ idxl r, (σ i).val)) ∈ IS_n).card := by
        refine 𝓨 (fun σ _ => el.symm.trans σ) ?_ (fun a _ b _ h => by
          ext i; have := congrArg (fun f => f (el i)) h; simpa using this) ?_
        · intro σ hσ
          rw [𝒜] at hσ ⊢
          refine ⟨𝒞 _, ?_⟩
          rcases hσ.2 with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have hsum : ∑ i ∈ idxl r, ((el.symm.trans σ) i).val =
              ∑ t ∈ 𝒝.filter (fun t : Fin Dl.card => Dl.card - (r.val + 1) ≤ t.val), (σ t).val := by
            refine 𝓏 (fun i _ => el.symm i) (fun i hi => by
              simp only [idxl, 𝒜, 𝒞, true_and] at hi ⊢
              change Dl.card - (r.val + 1) ≤ i.val; rw [hD_last]; exact hi)
              (fun a _ b _ h => el.symm.injective h)
              (fun t ht => ⟨el t, by
                simp only [idxl, 𝒜, 𝒞, true_and] at ht ⊢
                change 2 * m - (r.val + 1) ≤ t.val; rw [← hD_last]; exact ht, by simp⟩)
              (fun _ _ => rfl)
          rw [hsum]; exact hr
        · intro σ hσ
          rw [𝒜] at hσ
          refine ⟨el.trans σ, 𝒜.mpr ⟨𝒞 _, ?_⟩, by ext i; simp⟩
          rcases hσ.2 with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have hsum : ∑ t ∈ 𝒝.filter (fun t : Fin Dl.card => Dl.card - (r.val + 1) ≤ t.val), ((el.trans σ) t).val =
              ∑ i ∈ idxl r, (σ i).val := by
            refine 𝓏 (fun t _ => el t) (fun t ht => by
              simp only [idxl, 𝒜, 𝒞, true_and] at ht ⊢
              change 2 * m - (r.val + 1) ≤ t.val; rw [← hD_last]; exact ht)
              (fun a _ b _ h => el.injective h)
              (fun i hi => ⟨el.symm i, by
                simp only [idxl, 𝒜, 𝒞, true_and] at hi ⊢
                change Dl.card - (r.val + 1) ≤ i.val; rw [hD_last]; exact hi, by simp⟩)
              (fun _ _ => rfl)
          rw [hsum]; exact hr
      rw [hcard_eq, hD_last]; exact h25
    obtain ⟨ω, hAcc0_lb, hAccLast_lb, hTypeI_i, hTypeI_iiL, hTypeI_iiR⟩ :=
      step1_exists_good_split hm hK h3600 hs h4s_le htype1 D hD_bounds hD_first hD_last
        (centerInt k) δ IS_p IS_n hISp_le hISn_le
        (fun q => qtrIndices_card_le q)
        (fun Q => card_powerset_le_K Q K)
        (fun act bad _ hb => markov_orbit_avg act bad hb)
        (fun r B P _ hc => card_pi_filter_mul_le r B P hc)
        (fun c {i j} hij hj hprop ℓL ℓR sL sR hℓL hℓR JL JR hJLs hJLc hJRs hJRc hLR =>
          card_split_event_le hm hK h3600 (by omega) D hD_bounds
            pow_le_choose_mul_pow (fun h1 h2 => choose_le_choose_middle h1 h2)
            (fun r I x => card_equiv_subsetSum_eq_le (D r) rfl (hD_diss r).subsetSum_inj I x)
            (fun hne => qtrIndices_disjoint hne)
            (fun q => qtrIndices_card_ge q)
            qtrIndices_biUnion_univ
            (fun hij' hj' hprop' => exists_partial_block (by omega) hij' hj' hprop')
            (fun r B P _ hc => card_pi_filter_mul_le r B P hc)
            c hij hj hprop ℓL ℓR sL sR hℓL hℓR JL JR hJLs hJLc hJRs hJRc hLR)
        hbad_first hbad_last
    let T : Fin (4 * s) → Finset (ZMod k) := qtrSet D ω
    have hT_sub_D : ∀ ℓ : Fin (4 * s), T ℓ ⊆ D (blkIdx ℓ) := fun ℓ x hx => by
      rcases 𝒠.mp hx with ⟨i, _, rfl⟩; exact (ω (blkIdx ℓ) i).2
    have hT_ge : ∀ ℓ : Fin (4 * s), m / 2 ≤ (T ℓ).card := fun ℓ => by
      dsimp only [T, qtrSet]
      rw [𝓁 (fun a _ b _ e => (ω (blkIdx ℓ)).injective (Subtype.ext e))]
      have h1 := qtrIndices_card_ge (N := (D (blkIdx ℓ)).card) (qtrIdx ℓ)
      have h2 := (hD_bounds (blkIdx ℓ)).1
      omega
    have hT_pw : Pairwise fun ℓ₁ ℓ₂ : Fin (4 * s) => Disjoint (T ℓ₁) (T ℓ₂) := by
      intro ℓ₁ ℓ₂ hne
      by_cases hblk : blkIdx ℓ₁ = blkIdx ℓ₂
      · have hqne : qtrIdx ℓ₁ ≠ qtrIdx ℓ₂ := fun hq => hne (by
          rw [← posOf_blk_qtr ℓ₁, ← posOf_blk_qtr ℓ₂, hblk, hq])
        rw [𝒢]
        intro x hx1 hx2
        rcases 𝒠.mp hx1 with ⟨i₁, hi₁, rfl⟩
        rcases 𝒠.mp hx2 with ⟨i₂, hi₂, heq⟩
        have h1 : ∀ (j₁ j₂ : Fin s) (he : j₁ = j₂) (q₁ q₂ : Fin 4), q₁ ≠ q₂ →
            ∀ (a : Fin (D j₁).card) (b : Fin (D j₂).card),
              a ∈ qtrIndices (D j₁).card q₁ → b ∈ qtrIndices (D j₂).card q₂ →
              (ω j₁ a).val ≠ (ω j₂ b).val := by
          intro j₁ j₂ he q₁ q₂ hqn a b ha hb hveq
          subst he
          have hab : a = b := (ω j₁).injective (Subtype.ext hveq)
          exact 𝒢.mp (qtrIndices_disjoint hqn) ha (hab ▸ hb)
        exact h1 _ _ hblk _ _ hqne i₁ i₂ hi₁ hi₂ heq.symm
      · exact 𝒹 (hT_sub_D ℓ₁)
          (𝓋 (hT_sub_D ℓ₂) (hD_pw hblk))
    have hT_biUnion : (𝒝 : Finset (Fin (4 * s))).biUnion T = listUnion D_list := by
      rw [hlu_eq]
      ext x; simp only [𝓇, 𝒞, true_and]
      constructor
      · rintro ⟨ℓ, hx⟩; exact ⟨blkIdx ℓ, hT_sub_D ℓ hx⟩
      · rintro ⟨j, hx⟩
        let i := (ω j).symm ⟨x, hx⟩
        have hi_un : i ∈ (𝒝 : Finset (Fin 4)).biUnion (qtrIndices (D j).card) := by
          rw [qtrIndices_biUnion_univ]; exact 𝒞 _
        rcases 𝓇.mp hi_un with ⟨q, _, hiq⟩
        refine ⟨posOf j q, ?_⟩
        obtain ⟨hb, hq⟩ := blk_qtr_posOf j q
        have hmem : ∀ (ℓ : Fin (4 * s)), blkIdx ℓ = j → qtrIdx ℓ = q → x ∈ T ℓ := by
          intro ℓ hbe hqe
          dsimp only [T, qtrSet]
          have hmem' : ∀ (j' : Fin s) (hj : j' = j) (q' : Fin 4) (hq' : q' = q),
              x ∈ (qtrIndices (D j').card q').image fun t => (ω j' t).val := by
            intro j' hj q' hq'; subst hj; subst hq'
            exact 𝒠.mpr ⟨i, hiq, by simp [i]⟩
          exact hmem' (blkIdx ℓ) hbe (qtrIdx ℓ) hqe
        exact hmem (posOf j q) hb hq
    have hδ_sum : δ = ∑ ℓ : Fin (4 * s), ∑ x ∈ T ℓ, x := by
      dsimp only [δ]; rw [← hT_biUnion, 𝕞 (fun a _ b _ hne => hT_pw hne)]
    let endD := blkOff p.length T (4 * s)
    let Acc0 : Finset (Fin (T (firstQtr hs)).card ≃ T (firstQtr hs)) :=
      𝒝.filter fun t₀ => ∀ r : Fin K,
        centerInt k (-(∑ i ∈ 𝒝.filter (fun i : Fin (T (firstQtr hs)).card => i.val < r.val + 1), (t₀ i).val)) ∉ IS_p ∧
        centerInt k ((∑ i ∈ 𝒝.filter (fun i : Fin (T (firstQtr hs)).card => i.val < r.val + 1), (t₀ i).val) - δ) ∉ IS_n
    let AccLast : Finset (Fin (T (lastQtr hs)).card ≃ T (lastQtr hs)) :=
      𝒝.filter fun tl => ∀ r : Fin K,
        centerInt k ((∑ i ∈ 𝒝.filter (fun i : Fin (T (lastQtr hs)).card => (T (lastQtr hs)).card - (r.val + 1) ≤ i.val), (tl i).val) - δ) ∉ IS_p ∧
        centerInt k (-(∑ i ∈ 𝒝.filter (fun i : Fin (T (lastQtr hs)).card => (T (lastQtr hs)).card - (r.val + 1) ≤ i.val), (tl i).val)) ∉ IS_n
    have hA_pos : 1 ≤ A.card := hAne.card_pos
    obtain ⟨t, ht0, htl, hPermPair, hTypeII⟩ :=
      step2_exists_good_orderings hs hA_pos h4K2 h4000K htype2 T hT_ge
        pow_le_choose_mul_pow (fun h1 h2 => choose_le_choose_middle h1 h2)
        (fun ℓ I x => card_equiv_subsetSum_eq_le (T ℓ) rfl ((hD_diss (blkIdx ℓ)).subset (hT_sub_D ℓ)).subsetSum_inj I x)
        (fun ℓ F hF => permissible_partner_count (T ℓ) rfl (le_trans h4K2 (hT_ge ℓ)) F hF)
        Acc0 hAcc0_lb AccLast hAccLast_lb p.length (sideSum p n endD)
    obtain ⟨hcard_eq, e, he_sum⟩ :=
      build_ordered_equiv A' P N T hPN_disj hT_pw
        (by rw [hT_biUnion]; exact hPN_D_disj)
        (by rw [hT_biUnion]; exact hcov_D)
        p n hp_nd hp_cast hp_inj hn_nd hn_cast hn_inj t
    have h2K_lt_T : ∀ ℓ : Fin (4 * s), 2 * K < (T ℓ).card := fun ℓ => by
      have := hT_ge ℓ; dsimp only [m, K] at this ⊢; omega
    have hAcc0_mem := (𝒜.mp ht0).2
    have hAccLast_mem := (𝒜.mp htl).2
    have hTypeI_i' : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < 4 * s) (_hprop : ¬(i = 0 ∧ j = 4 * s - 1))
        (sL sR : Bool) (SL SR : Finset (ZMod k)),
        SL.card ≤ K → SR.card ≤ K →
        (sL = true → ∃ _ : 0 < i, SL ⊆ T ⟨i - 1, by omega⟩) → (sL = false → SL ⊆ T ⟨i, by omega⟩) →
        (sR = true → ∃ _ : j + 1 < 4 * s, SR ⊆ T ⟨j + 1, by omega⟩) → (sR = false → SR ⊆ T ⟨j, by omega⟩) →
        (i = j → sL = false → sR = false → Disjoint SL SR) →
        (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val ∧ ℓ.val ≤ j), ∑ x ∈ T ℓ, x) +
        (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) +
        (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) ≠ 0 := by
      intro i j hij hj hprop sL sR SL SR hSLc hSRc hSLt hSLf hSRt hSRf hdisj
      have h := hTypeI_i i j hij hj hprop sL sR SL SR hSLc hSRc hSLt hSLf hSRt hSRf hdisj
      dsimp only [T]; simpa only [sum_qtrSet] using h
    have hTypeI_iiL' : ∀ z ∈ IS_p, ∀ (j : ℕ) (hj : j + 1 < 4 * s) (sR : Bool) (SR : Finset (ZMod k)),
        SR.card ≤ K → (if sR then SR ⊆ T ⟨j + 1, by omega⟩ else SR ⊆ T ⟨j, by omega⟩) →
        (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => ℓ.val ≤ j), ∑ x ∈ T ℓ, x) +
        (if sR then ∑ x ∈ SR, x else -(∑ x ∈ SR, x)) ≠ 0 := by
      intro z hz j hj sR SR hSRc hSRsub
      have h := hTypeI_iiL z hz j hj sR SR hSRc hSRsub
      dsimp only [T]; simpa only [sum_qtrSet] using h
    have hTypeI_iiR' : ∀ z ∈ IS_n, ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < 4 * s) (sL : Bool) (SL : Finset (ZMod k)),
        SL.card ≤ K → (if sL then SL ⊆ T ⟨i - 1, by omega⟩ else SL ⊆ T ⟨i, by omega⟩) →
        (z : ZMod k) + (∑ ℓ ∈ (𝒝 : Finset (Fin (4 * s))).filter (fun ℓ => i ≤ ℓ.val), ∑ x ∈ T ℓ, x) +
        (if sL then ∑ x ∈ SL, x else -(∑ x ∈ SL, x)) ≠ 0 := by
      intro z hz i hi0 hi sL SL hSLc hSLsub
      have h := hTypeI_iiR z hz i hi0 hi sL SL hSLc hSLsub
      dsimp only [T]; simpa only [sum_qtrSet] using h
    have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
    have hseqA' : IsSequencing A' :=
      isSequencing_of_two_sided_valid_equiv A' e fun a b hab hbA hprop => by
        rw [he_sum a b (le_of_lt hab) hbA]
        by_cases hT2 : ∃ ℓ : Fin (4 * s), K ≤ (blkSlice p.length T a b ℓ).card ∧ (blkSlice p.length T a b ℓ).card ≤ (T ℓ).card - K
        · exact hTypeII a b hab (hA'_card ▸ hbA) hT2
        · push Not at hT2
          have hnoT2 : ∀ ℓ : Fin (4 * s), ¬(K ≤ (blkSlice p.length T a b ℓ).card ∧ (blkSlice p.length T a b ℓ).card ≤ (T ℓ).card - K) :=
            fun ℓ ⟨h1, h2⟩ => absurd h2 (not_le.mpr (hT2 ℓ h1))
          have hbA' : b ≤ endD + n.length := hcard_eq.symm ▸ hbA
          have hprop' : ¬(a = 0 ∧ b = endD + n.length) := hcard_eq.symm ▸ hprop
          rcases sfull_interval_classify hs hK_pos T p.length endD rfl h2K_lt_T hnoT2 with
            hA | ⟨h0f, hlf⟩ | ⟨ℓ_max, hj_next, ha_p, hb_D, hmax_f, hns, hbhi⟩ |
            ⟨ℓ_min, hi_pos, ha_p, hb_D, hmin_f, hps, halo⟩ |
            ⟨ℓ_min, ℓ_max, ha_p, hb_D, hij, hprop_ij, hmin_f, hmax_f, hso, halo, hbhi⟩
          · exact caseA_Sfull_empty hk hs D T t p n endD rfl hD_diss hT_sub_D hT_pw h2K_lt_T
              hp_pos hn_neg hp_sum_lt hn_sum_lt IS_p IS_n hISp_mem hISn_mem
              (fun r => (hAcc0_mem r).1) (fun r => (hAccLast_mem r).2) hPermPair hab hbA' hA
          · exact caseB_Sfull_univ hk hs D T t p n endD rfl hT_sub_D h2K_lt_T hD0_disj_Dl δ hδ_sum
              (by rw [hD0_eq, hDl_eq]; exact hδ_not_fl) (by rw [hD0_eq, hDl_eq]; exact hδ_diss_fl)
              hp_pos hn_neg hp_sum_lt hn_sum_lt hδ_pos hδ_lt hvalid_pn IS_p IS_n hISp_mem hISn_mem
              (fun r => (hAcc0_mem r).2) (fun r => (hAccLast_mem r).1) hbA' hprop' h0f hlf
          · exact caseC1_left T t p n endD rfl h2K_lt_T IS_p hISp_mem hTypeI_iiL' ℓ_max hj_next ha_p hb_D hmax_f hns hbhi
          · exact caseC2_right T t p n endD rfl h2K_lt_T IS_n hISn_mem hTypeI_iiR' hbA' ℓ_min hi_pos ha_p hb_D hmin_f hps halo
          · exact caseC3_mid T t p n endD rfl h2K_lt_T hTypeI_i' hab ha_p hb_D ℓ_min ℓ_max hij hprop_ij hmin_f hmax_f hso halo hbhi
    exact isSequencing_of_smul_unit A u hseqA'

end Arxiv2602Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_19989.main := by
  refine ⟨1 / 1000000, by norm_num, fun k hk A h0 hcard => ?_⟩
  have hp_ge : 2 ≤ k.minFac := Nat.Prime.two_le (𝕏 (by omega))
  by_cases hlog : 𝔍 (k.minFac : ℝ) < (10 : ℝ) ^ 15
  · exact Arxiv2602Proof.isSequencing_of_card_le_one A
      (Arxiv2602Proof.card_le_one_of_log_lt hp_ge hcard hlog)
  · push Not at hlog
    by_cases hAemp : A = ∅
    · exact Arxiv2602Proof.isSequencing_of_card_le_one A (by simp [hAemp])
    · exact Arxiv2602Proof.isSequencing_regime2 hk A h0
        (𝓸.mpr hAemp) hcard hlog
