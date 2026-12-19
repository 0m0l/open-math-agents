import OMAStatements.S_mo_335226
open Bool renaming false_eq_true → 𝓿,not_false → Ķ,not_true → ķ
open Finset renaming mem_filter → 𝒝,range → 𝒞,sum_congr → 𝒠,mem_range → 𝒡,mem_univ → 𝒣,mem_sdiff → 𝒥,sum_eq_single → 𝒦,univ → 𝒧,mem_image → 𝒩,sum_eq_zero → 𝒬,mem_singleton_self → 𝒭,disjoint_left → 𝒯,mem_product → 𝒲,mem_singleton → 𝒳,mem_powerset → 𝒵,sum_sub_distrib → 𝒹,card_image_of_injective → 𝒽,card_union_of_disjoint → 𝒾,mem_insert → 𝓁,mem_insert_self → 𝓂,sum_const → 𝓃,disjoint_right → 𝓅,mem_image_of_mem → 𝓇,mem_union → 𝓊,mul_sum → 𝓍,sum_ite_eq' → 𝓎,card_eq_one → 𝓏,sum_add_distrib → 𝓐,mem_compl → 𝓒,mem_erase → 𝓖,card_univ → 𝓙,sdiff_eq_empty_iff_subset → 𝓚,mem_insert_of_mem → 𝓜,card_eq_zero → 𝓦,sum_ite_eq → 𝓩,eq_of_subset_of_card_le → 𝓰,mem_union_left → 𝓱,disjoint_sdiff_inter → 𝓲,sum_filter → 𝓳,mem_union_right → 𝓴,erase_insert → 𝓵,card_bij → 𝓷,sum_range_succ → 𝓻,card_singleton → 𝓼,image_union → 𝓽,sdiff_union_inter → 𝔀,card_erase_of_mem → 𝔁,sum_range_add → 𝔂,Icc → 𝔅,mem_inter → 𝔈,sum_mul → 𝔊,disjoint_iff_inter_eq_empty → 𝔋,image_val_of_injOn → 𝔎,card_compl → 𝔐,inter_eq_left → 𝔑,mem_powersetCard → 𝔖,mem_biUnion → 𝔙,sum_neg_distrib → 𝔚,sum_comm → 𝔛,Nonempty → 𝔜,card_insert_of_notMem → 𝔝,sum_const_zero → 𝔥,mem_Icc → 𝔨,inter_subset_right → 𝔬,induction_on → 𝔮,card_le_card → 𝔯,subset_univ → 𝔴,prod_range_succ → 𝔶,sum_fiberwise_of_maps_to → 𝔸,prod_const_one → 𝔿,prod_eq_one → 𝕈,image_image → 𝕉,card → 𝕏,sum_insert → 𝕒,prod_const → 𝕓,sum_range_reflect → 𝕖,prod_mul_distrib → 𝕙,sum_range_succ' → 𝕜,card_pos → 𝕞,biUnion_insert → 𝕢,sum_bij → 𝕪,mem_coe → 𝕫,sum_range_one → 𝕯,subset_insert → 𝕰,sum_product' → 𝕱,card_le_univ → 𝕲,sum_subset → 𝕶,prod_congr → 𝕷,inter_comm → 𝕸,card_range → 𝕹,card_empty → 𝕺,union_inter_distrib_right → 𝕻,card_union_add_card_inter → 𝕼,disjoint_biUnion_right → 𝖃,sum_pair → 𝖄,sum_bij' → 𝖅,smul_sum → 𝖆,prod_ite → 𝖇,sdiff_union_of_subset → 𝖈,nonempty_iff_ne_empty → 𝖉,singleton_injective → 𝖍,union_subset_union → 𝖐,sdiff_subset_sdiff → 𝖑,image_subset_image → 𝖒,disjoint_singleton → 𝖓,card_powersetCard → 𝖚,mem_of_mem_erase → 𝖜,powerset_univ → Ď,erase_subset → đ,card_biUnion → Ē,prod_insert → Ė,union_comm → ĝ,sum_apply → Ġ,prod_pos → ĥ,prod_bij → Ħ,mem_Ico → ĭ,dvd_sum → Į,filter → ĳ,val → ļ,Ico → Ľ
open Finset.Subset renaming antisymm → 𝔱
open Fintype renaming card → 𝒪,card_fin → 𝒷,card_congr → 𝒼,card_perm → 𝓧,card_coe → 𝓭,card_prod → 𝔣,card_subtype_compl → 𝔧,equivOfCardEq → 𝔷,card_sigma → 𝕆,sum_sum_type → 𝕦,sum_prod_type → ā,card_subtype → Ĉ,sum_equiv → Ĕ,card_bool → ĕ,card_pos → Ĝ
open Function renaming comp_apply → 𝔔,Injective → 𝕄
open Function.Embedding renaming coeFn_mk → 𝕧
open Int renaming cast → 𝒸,castRingHom → 𝒻,ediv_mul_cancel → 𝓪,cast_natCast → 𝔘,cast_sub → 𝔞,coe_castRingHom → 𝔲,cast_one → 𝔹,induction_on → 𝕀,cast_mul → 𝕣,cast_pow → 𝖁,cast_neg → 𝖂,cast_zero → ă,natAbs_natCast → ģ,cast_injective → Ĥ,cast_sum → Ń,cast_ite → ń
open List renaming range → 𝖔,pairwise_lt_range → Č,pairwise_map → Ģ,mem_map → Ļ
open Matrix renaming of_apply → 𝒤,mul_apply → 𝒨,mul_assoc → 𝒱,det_mul → 𝒶,diagonal → 𝒺,of → 𝒿,trace → 𝓄,one_apply → 𝓑,diagonal_mul → 𝓓,mul_diagonal → 𝓗,transpose_apply → 𝓘,det_one → 𝓠,map_apply → 𝓥,mul_smul → 𝔆,smul_mul → 𝔏,trace_mul_comm → 𝔤,trace_smul → 𝔦,transpose_mul → 𝔩,det_diagonal → 𝔭,diagonal_apply → 𝔾,det_succ_column_zero → 𝕅,smul_apply → 𝕑,diagonal_apply_eq → 𝕕,submatrix_apply → 𝕛,reindex_apply → 𝕮,fromBlocks → 𝕵,diag → 𝖀,reindex → 𝖋,one_mul → 𝖌,mulVec → 𝖕,trace_transpose → 𝖟,nonsing_inv_mul → Ā,det_transpose → ċ,trace_sum → Ğ,mulVecLin → ğ,mul_one → ī,add_mul → Ĭ,det → ĺ
open Multiset renaming replicate → 𝓉,prod_cons → 𝓌,map_cons → 𝓔,map_map → 𝓣,exists_mem_of_ne_zero → 𝓬,induction_on → 𝓺,eq_of_mem_replicate → 𝔄,sum_zero → 𝔡,mem_cons → 𝔢,cons_erase → 𝔪,filter_eq_self → 𝔳,filter_add → 𝕁,prod_zero → 𝕂,map_congr → 𝕃,sum_cons → 𝕌,map_zero → 𝕍,map_add → 𝕔,filter → 𝕚,notMem_zero → 𝕠,filter_cons → 𝕡,mem_map → 𝕴,replicate_succ → 𝖎,prod_replicate → 𝖏,singleton_add → 𝖗,map_replicate → 𝖘,filter_eq_nil → 𝖙,map_const' → ć,card_cons → Ċ,card_pos → Đ,sum_add → ē
open Nat renaming choose → 𝒜,Partition → 𝒢,mod_eq_of_lt → 𝒰,mod_lt → 𝒴,factorial_pos → 𝓆,add_sub_cancel_left → 𝓈,factorial_dvd_factorial → 𝓋,mod_add_mod → 𝓛,choose_succ_succ → 𝓡,factorial_succ → 𝓢,choose_eq_zero_of_lt → 𝓨,factorial_ne_zero → 𝓫,sub_add_cancel → 𝓮,choose_mul_factorial_mul_factorial → 𝓯,even_iff → 𝓶,add_mod_right → 𝓸,not_dvd_of_pos_of_lt → 𝔃,cast_add → 𝔉,cast_ne_zero → 𝔌,choose_zero_right → 𝔍,odd_iff → 𝔒,ne_of_gt → 𝔓,card_eq_fintype_card → 𝔕,gcd_dvd_left → 𝔗,div_mul_cancel → 𝔟,add_mod → 𝔫,mod_self → 𝔰,mul_div_cancel → 𝔵,succ_le_of_lt → 𝔺,mul_div_cancel' → 𝕇,cast_one → 𝕊,lt_of_lt_of_le → 𝕐,mul_pos → 𝕗,gcd_dvd_right → 𝕘,succ_lt_succ → 𝕝,mul_factorial_pred → 𝕤,cast_smul_eq_nsmul → 𝕥,even_or_odd → 𝕨,div_add_mod → 𝕩,choose_pos → 𝕳,add_sub_cancel → 𝕽,succ_pos → 𝕿,zero_le → 𝖊,mul_lt_mul_of_pos_right → 𝖖,add_le_add → 𝖛,factorial → Ă,mul_sub_left_distrib → Ą,mul_dvd_mul_iff_left → ą,gcd_pos_of_pos_right → Ć,sub_zero → ď,mod_mod → ė,dvd_gcd → Ę,Coprime → ę,mul_right_cancel → Ě,mul_dvd_mul_left → ě,factorial_zero → ġ,gcd_zero_left → ĩ,dvd_factorial → Ī,le_add_right → İ,gcd_mul_left → ı,coprime_comm → Ĳ,lt_succ_iff → Ĵ,gcd_eq_left → ĵ,prime_two → Ĺ,sub_self → ľ,gcd_self → Ŀ,div_self → ŀ,cast_mul → Ł,card_Ico → ł
open Nat.Partition renaming indiscrete → 𝓀,parts → Ņ,ofSums → ņ,ext_iff → Ň,ext → ň
open Polynomial renaming map_mul → 𝔇,map_X → 𝕎,map_pow → 𝕬,map_one → 𝕭,map_sub → 𝖝,map_add → 𝖞,map_C → ĉ
open Set renaming range → 𝓹,InjOn → į
open ZMod renaming natCast_zmod_val → 𝓾,val_natCast_of_lt → 𝕟,intCast_zmod_eq_zero_iff_dvd → 𝕾,card → ħ,val_natCast → Ĩ


/-!
Proof of MathOverflow 335226 (OMA.S_mo_335226.main): Richard Stanley's conjectures (a) and (b)
on the Smith normal form of the action of the `n`-cycle conjugacy class sum `K_{(n)}` on the
center of `ℚ[S_n]` in the conjugacy-class basis `{K_μ : μ ⊢ n}`.
Credit: @thechendev-tech
-/

namespace OMA.P_mo_335226

open OMA.S_mo_335226 Polynomial
noncomputable def F_poly {n : ℕ} (μ : 𝒢 n) : Polynomial ℤ := (μ.parts.map fun a => (1 : Polynomial ℤ) - (-X) ^ a).prod
noncomputable def P_poly {n : ℕ} (μ : 𝒢 n) : Polynomial ℤ := F_poly μ /ₘ (X + 1)
noncomputable def H_mat (n : ℕ) : Matrix (𝒢 n) (Fin n) ℤ := 𝒿 fun μ k => (P_poly μ).coeff k.val
noncomputable def C_mat (n : ℕ) : Matrix (𝒢 n) (Fin n) ℤ := 𝒿 fun μ k => ((conjClass μ).card : ℤ) * (P_poly μ).coeff k.val
noncomputable def D_mat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := 𝒺 fun k => ((-1 : ℚ) ^ k.val) / ((n : ℚ) * (𝒜 (n - 1) k.val : ℚ))
noncomputable def Q_u {n : ℕ} (μ : 𝒢 n) : Polynomial ℤ := ((conjClass μ).card : ℤ) • (P_poly μ).comp (X - 1)
def gScale (n s : ℕ) : ℕ := n.factorial / (s.factorial * Nat.gcd (s + 1) n)
def B₂_mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := 𝒿 fun s k => (gScale n s.val : ℤ) * (𝒜 s.val k.val : ℤ)
def B₁_odd (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := 𝒿 fun r k =>
   if r.val = 0 then
     if k.val = m then (2 * m + 1 : ℤ) else 0
   else if r.val <= m then
     let j := r.val - 1
     (if k.val = j then 1 else 0) - (if k.val = 2 * m - j then 1 else 0)
   else
     let j := r.val - 1 - m
     (if k.val = j then 2 else 0) - (if k.val = m then 2 * (-1 : ℤ) ^ (j + m) else 0)
def B₁_even (p : ℕ) : Matrix (Fin (2 * p)) (Fin (2 * p)) ℤ := 𝒿 fun r k =>
   if r.val = 0 then
     if k.val = 0 then (2 * p : ℤ) else 0
   else if r.val <= p then
     let j := r.val - 1
     (if k.val = j then 1 else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)
   else
     let j := r.val - p
     (if k.val = j then 2 else 0) - (if k.val = 0 then 2 * (-1 : ℤ) ^ j else 0)
namespace Mod1
open scoped Matrix
def permPart {n : ℕ} (σ : Equiv.Perm (Fin n)) : 𝒢 n where
 parts := σ.partition.parts
 parts_pos := σ.partition.parts_pos
 parts_sum := by simpa [𝒷] using σ.partition.parts_sum
lemma mem_conjClass_iff {n : ℕ} {μ : 𝒢             n} {σ : Equiv.Perm (Fin n)} :
   σ ∈ conjClass μ ↔ permPart σ = μ := by
 simp [conjClass,Ň,permPart]
lemma pp_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
   (permPart σ).parts = σ.cycleType + 𝓉 (n - σ.support.card) 1 := by
 simp [permPart,Equiv.Perm.partition,𝒷]
lemma indisc_parts {n : ℕ} (hn : 1 <= n) :
   (𝓀 n).parts = {n} := by
 have hn0 : n ≠ 0 := by omega
 simp [𝓀,ņ,hn0]
lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
   (t \ s).card = t.card - s.card := by
 have h1 : (t \ s).card + s.card = t.card := by rw [<- 𝒾 Finset.sdiff_disjoint,𝖈 h]
 omega
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α -> Prop)
   [DecidablePred p] :
   (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
 rw [<- 𝒾 (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
 congr 1
 ext x
 by_cases hx : p x <;> simp [hx]
noncomputable def qPoly (a : ℕ) : Polynomial ℤ := ∑ i ∈ 𝒞 a, (-X) ^ i
lemma X_add_one_monic : (X + 1 : Polynomial ℤ).Monic := by simpa using monic_X_add_C (1 : ℤ)
lemma X_add_one_mul_qPoly (a : ℕ) :
   (X + 1 : Polynomial ℤ) * qPoly a = 1 - (-X) ^ a := by
 unfold qPoly
 induction a with
 | zero => simp
 | succ a ih =>
   rw [𝓻,mul_add,ih]
   ring
lemma eval_neg_one_qPoly (a : ℕ) :
   eval (-1 : ℤ) (qPoly a) = (a : ℤ) := by
 unfold qPoly
 induction a with
 | zero => simp
 | succ a ih =>
   rw [𝓻,eval_add,ih]
   simp
lemma F_poly_factor_of_mem {n : ℕ} (μ : 𝒢 n) {a : ℕ} (ha : a ∈ μ.parts) :
   F_poly μ = (X + 1) * (qPoly a * ((μ.parts.erase a).map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod) := by
 unfold F_poly
 conv_lhs => rw [<- 𝔪 ha]
 rw [𝓔,𝓌,<- X_add_one_mul_qPoly,mul_assoc]
lemma X_add_one_mul_P_poly {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (X + 1) * P_poly μ = F_poly μ := by
 have hne : μ.parts ≠ 0 := by
   intro h0
   have hs := μ.parts_sum
   rw [h0,𝔡] at hs
   omega
 obtain ⟨a, ha⟩ := 𝓬 hne
 have hdvd : (X + 1 : Polynomial ℤ) ∣ F_poly μ := ⟨_, F_poly_factor_of_mem μ ha⟩
 have hmod : F_poly μ %ₘ (X + 1) = 0 := (modByMonic_eq_zero_iff_dvd X_add_one_monic).2 hdvd
 have h := modByMonic_add_div (F_poly μ) (X + 1)
 rw [hmod,zero_add] at h
 exact h
lemma P_poly_eq_of_mem {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) {a : ℕ}
   (ha : a ∈ μ.parts) :
   P_poly μ = qPoly a * ((μ.parts.erase a).map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod := by
 apply mul_left_cancel₀ X_add_one_monic.ne_zero
 rw [X_add_one_mul_P_poly hn μ,F_poly_factor_of_mem μ ha]
lemma natDegree_multiset_prod_le (s : Multiset ℕ) :
   (s.map fun a => (1 : Polynomial ℤ) - (-X) ^ a).prod.natDegree <= s.sum := by
 induction s using 𝓺 with
 | empty => simp
 | cons a s ih =>
   rw [𝓔,𝓌,𝕌]
   have h1 : ((1 : Polynomial ℤ) - (-X) ^ a).natDegree <= a := by
     calc ((1 : Polynomial ℤ) - (-X) ^ a).natDegree
         <= max (1 : Polynomial ℤ).natDegree ((-X) ^ a).natDegree := natDegree_sub_le _ _
       _ <= max 0 (a * (-X : Polynomial ℤ).natDegree) := by
           gcongr
           . simp
           . exact natDegree_pow_le
       _ = a := by simp
   exact (natDegree_mul_le).trans (𝖛 h1 ih)
lemma natDegree_F_poly_le {n : ℕ} (μ : 𝒢             n) :
   (F_poly μ).natDegree <= n := by
 simpa [F_poly,μ.parts_sum] using natDegree_multiset_prod_le μ.parts
lemma natDegree_P_poly_lt {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (P_poly μ).natDegree < n := by
 by_cases hp : P_poly μ = 0
 . rw [hp,natDegree_zero]
   omega
 . have hmul := X_add_one_mul_P_poly hn μ
   have hdegX : (X + 1 : Polynomial ℤ).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
   have hdeg : (F_poly μ).natDegree = 1 + (P_poly μ).natDegree := by rw [<- hmul,natDegree_mul X_add_one_monic.ne_zero hp,hdegX]
   have hle := natDegree_F_poly_le μ
   omega
lemma eval_neg_one_P_poly {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   eval (-1 : ℤ) (P_poly μ) =
     if μ = 𝓀 n then (n : ℤ) else 0 := by
 have hne : μ.parts ≠ 0 := by
   intro h0
   have hs := μ.parts_sum
   rw [h0,𝔡] at hs
   omega
 obtain ⟨a, ha⟩ := 𝓬 hne
 rw [P_poly_eq_of_mem hn μ ha]
 by_cases hs : μ.parts.erase a = 0
 . have hparts : μ.parts = {a} := by
     rw [<- 𝔪 ha,hs]
     rfl
   have han : a = n := by
     have hsum := μ.parts_sum
     rw [hparts,Multiset.sum_singleton] at hsum
     exact hsum
   have hμ : μ = 𝓀 n := by
     ext
     rw [hparts,han,indisc_parts hn]
   rw [if_pos hμ,hs]
   simp [eval_neg_one_qPoly,han]
 . obtain ⟨b, hb⟩ := 𝓬 hs
   have hμ : μ ≠ 𝓀 n := by
     intro heq
     have hcard : μ.parts.card = 1 := by rw [heq,indisc_parts hn,Multiset.card_singleton]
     have hcard2 : μ.parts.card = (μ.parts.erase a).card + 1 := by
       conv_lhs => rw [<- 𝔪 ha]
       simp
     have hbpos : 0 < (μ.parts.erase a).card := Đ.2 hs
     omega
   rw [if_neg hμ]
   rw [eval_mul]
   have hprod0 :
       eval (-1 : ℤ)
         (((μ.parts.erase a).map fun c => (1 : Polynomial ℤ) - (-X) ^ c).prod) = 0 := by
     conv_lhs => rw [<- 𝔪 hb]
     rw [𝓔,𝓌,eval_mul]
     simp
   rw [hprod0,mul_zero]
lemma indiscrete_indicator {n : ℕ} (hn : 1 <= n) (σ : Equiv.Perm (Fin n)) :
   (if σ ∈ conjClass (𝓀 n) then (1 : ℚ) else 0) = (1 / (n : ℚ)) * ∑ k : Fin n, (-1 : ℚ) ^ k.val * ((P_poly (permPart σ)).coeff k.val : ℚ) := by
 have heval := eval_neg_one_P_poly hn (permPart σ)
 have hsum : eval (-1 : ℤ) (P_poly (permPart σ)) = ∑ k : Fin n, (-1 : ℤ) ^ k.val * (P_poly (permPart σ)).coeff k.val := by
   rw [eval_eq_sum_range' (natDegree_P_poly_lt hn (permPart σ)), Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k * (P_poly (permPart σ)).coeff k) n]
   refine 𝒠 rfl fun k _ => mul_comm _ _
 have hsumQ :
     (∑ k : Fin n, (-1 : ℚ) ^ k.val * ((P_poly (permPart σ)).coeff k.val : ℚ)) =
       if σ ∈ conjClass (𝓀 n) then (n : ℚ) else 0 := by
   have hcast :
       ((eval (-1 : ℤ) (P_poly (permPart σ)) : ℤ) : ℚ) =
         if σ ∈ conjClass (𝓀 n) then (n : ℚ) else 0 := by
     rw [heval]
     by_cases h : σ ∈ conjClass (𝓀 n)
     . rw [if_pos h,if_pos (mem_conjClass_iff.1 h)]; simp
     . rw [if_neg h,if_neg (fun h' => h (mem_conjClass_iff.2 h'))]; simp
   rw [<- hcast,hsum]
   push_cast
   rfl
 have hnQ : (n : ℚ) ≠ 0 := by positivity
 rw [hsumQ]
 split_ifs
 . field_simp [hnQ]
 . simp
lemma coeff_F_poly_zero {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (F_poly μ).coeff 0 = (P_poly μ).coeff 0 := by
 rw [<- X_add_one_mul_P_poly hn μ,add_mul,one_mul,coeff_add, coeff_X_mul_zero,zero_add]
lemma coeff_F_poly_succ {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) (k : ℕ) :
   (F_poly μ).coeff (k + 1) = (P_poly μ).coeff k + (P_poly μ).coeff (k + 1) := by
 rw [<- X_add_one_mul_P_poly hn μ,add_mul,one_mul,coeff_add, coeff_X_mul]
lemma coeff_X_add_one_pow (m k : ℕ) :
   ((X + 1 : Polynomial ℤ) ^ m).coeff k = (𝒜 m k : ℤ) := by
 induction m generalizing k with
 | zero =>
   cases k <;> simp [coeff_one]
 | succ m ih =>
   rw [pow_succ',add_mul,one_mul,coeff_add]
   cases k with
   | zero =>
     rw [coeff_X_mul_zero,zero_add,ih 0]
     simp
   | succ k =>
     rw [coeff_X_mul,ih k,ih (k + 1),𝓡]
     push_cast
     ring
lemma P_poly_one_coeff {n : ℕ} (hn : 1 <= n) (k : ℕ) :
   (P_poly (permPart (1 : Equiv.Perm (Fin n)))).coeff k = (𝒜 (n - 1) k : ℤ) := by
 have hparts : (permPart (1 : Equiv.Perm (Fin n))).parts = 𝓉 n 1 := by
   rw [pp_parts]
   simp
 have hF : F_poly (permPart (1 : Equiv.Perm (Fin n))) = (X + 1 : Polynomial ℤ) ^ n := by
   unfold F_poly
   rw [hparts,𝖘,𝖏]
   congr 1
   ring
 have hP : P_poly (permPart (1 : Equiv.Perm (Fin n))) = (X + 1 : Polynomial ℤ) ^ (n - 1) := by
   apply mul_left_cancel₀ X_add_one_monic.ne_zero
   rw [X_add_one_mul_P_poly hn,hF,<- pow_succ',𝓮 hn]
 rw [hP,coeff_X_add_one_pow]
abbrev SubK (n k : ℕ) := {S : Finset (Fin n) // S.card = k}
def pairsOf {α : Type*} [LinearOrder α] (S : Finset α) : Finset (α × α) := (S ×ˢ S).filter fun p => p.1 < p.2
def invCount {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) (S : Finset α) : ℕ := ((S ×ˢ S).filter fun p => p.1 < p.2 /\ σ p.2 < σ p.1).card
def invSign {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) (S : Finset α) : ℚ := (-1 : ℚ) ^ invCount σ S
lemma invSign_eq_prod {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) (S : Finset α) :
   invSign σ S = ∏ p ∈ pairsOf S, if σ p.2 < σ p.1 then (-1 : ℚ) else 1 := by
 unfold invSign invCount pairsOf
 rw [𝖇,𝔿,mul_one,𝕓,Finset.filter_filter]
lemma invSign_empty {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) :
   invSign σ (∅ : Finset α) = 1 := by
 simp [invSign,invCount]
lemma invSign_one {α : Type*} [LinearOrder α] (S : Finset α) :
   invSign (1 : Equiv.Perm α) S = 1 := by
 rw [invSign_eq_prod]
 refine 𝕈 fun p hp => ?_
 have hlt : p.1 < p.2 := (𝒝.1 hp).2
 simp [not_lt_of_gt hlt]
lemma invSign_sq {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) (S : Finset α) :
   invSign σ S * invSign σ S = 1 := by
 unfold invSign
 rw [<- pow_add,<- two_mul,pow_mul]
 norm_num
lemma invSign_mul {α : Type*} [LinearOrder α] (σ τ : Equiv.Perm α) (S : Finset α) :
   invSign (σ * τ) S = invSign σ (S.image τ) * invSign τ S := by
 rw [invSign_eq_prod,invSign_eq_prod,invSign_eq_prod]
 let f : α × α -> α × α := fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
 have hbij :
     (∏ p ∈ pairsOf (S.image τ), if σ p.2 < σ p.1 then (-1 : ℚ) else 1) = ∏ p ∈ pairsOf S, if σ (f p).2 < σ (f p).1 then (-1 : ℚ) else 1 := by
   symm
   refine Ħ (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
   . intro p hp
     rcases 𝒝.1 hp with ⟨hmem, hlt⟩
     rcases 𝒲.1 hmem with ⟨hp1, hp2⟩
     have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
     unfold pairsOf f
     rcases lt_or_gt_of_ne hne with h1 | h2
     . rw [if_pos h1]
       exact 𝒝.2 ⟨𝒲.2
         ⟨𝓇 _ hp1, 𝓇 _ hp2⟩, h1⟩
     . rw [if_neg (not_lt_of_gt h2)]
       exact 𝒝.2 ⟨𝒲.2
         ⟨𝓇 _ hp2, 𝓇 _ hp1⟩, h2⟩
   . intro p hp q hq hfg
     have hp_lt : p.1 < p.2 := (𝒝.1 hp).2
     have hq_lt : q.1 < q.2 := (𝒝.1 hq).2
     dsimp only [f] at hfg
     split_ifs at hfg with h1 h2 h2
     . have e1 := τ.injective (Prod.mk.inj hfg).1
       have e2 := τ.injective (Prod.mk.inj hfg).2
       exact Prod.ext e1 e2
     . have e1 := τ.injective (Prod.mk.inj hfg).1
       have e2 := τ.injective (Prod.mk.inj hfg).2
       rw [e1,e2] at hp_lt
       exact absurd hp_lt (not_lt_of_gt hq_lt)
     . have e1 := τ.injective (Prod.mk.inj hfg).1
       have e2 := τ.injective (Prod.mk.inj hfg).2
       rw [e1,e2] at hp_lt
       exact absurd hp_lt (not_lt_of_gt hq_lt)
     . have e1 := τ.injective (Prod.mk.inj hfg).1
       have e2 := τ.injective (Prod.mk.inj hfg).2
       exact Prod.ext e2 e1
   . rintro ⟨q1, q2⟩ hq
     rcases 𝒝.1 hq with ⟨hmem, hlt⟩
     rcases 𝒲.1 hmem with ⟨hq1, hq2⟩
     rcases 𝒩.1 hq1 with ⟨a, ha, rfl⟩
     rcases 𝒩.1 hq2 with ⟨b, hb, rfl⟩
     have hne : a ≠ b := fun h => ne_of_lt hlt (congrArg τ h)
     rcases lt_or_gt_of_ne hne with hab | hba
     . refine ⟨(a, b), 𝒝.2 ⟨𝒲.2 ⟨ha, hb⟩, hab⟩, ?_⟩
       simp [f,hlt]
     . refine ⟨(b, a), 𝒝.2 ⟨𝒲.2 ⟨hb, ha⟩, hba⟩, ?_⟩
       simp [f,not_lt_of_gt hlt]
 rw [hbij,<- 𝕙]
 refine 𝕷 rfl fun p hp => ?_
 have hlt : p.1 < p.2 := (𝒝.1 hp).2
 have hne1 : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
 have hne2 : σ (τ p.1) ≠ σ (τ p.2) := fun h => hne1 (σ.injective h)
 dsimp only [f,Equiv.Perm.mul_apply]
 rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
 . simp [h1,not_lt_of_gt h1,not_lt_of_gt h2]
 . simp [h1,h2,not_lt_of_gt h1]
 . simp [h1,h2,not_lt_of_gt h1,not_lt_of_gt h2]
 . simp [h1,h2,not_lt_of_gt h1,not_lt_of_gt h2]
lemma invSign_swap_univ {α : Type*} [Fintype α] [LinearOrder α] {x y : α} (hxy : x ≠ y) :
   invSign (Equiv.swap x y) (𝒧 : Finset α) = -1 := by
 suffices hlt : ∀ {u v : α}, u < v -> invSign (Equiv.swap u v) (𝒧 : Finset α) = -1 by
   rcases lt_or_gt_of_ne hxy with h | h
   . exact hlt h
   . rw [Equiv.swap_comm]
     exact hlt h
 intro u v huv
 unfold invSign invCount
 let I := ((𝒧 ×ˢ 𝒧 : Finset (α × α)).filter
   fun p => p.1 < p.2 /\ Equiv.swap u v p.2 < Equiv.swap u v p.1)
 let M := (𝒧 : Finset α).filter fun z => u < z /\ z < v
 let A : Finset (α × α) := {(u, v)}
 let B : Finset (α × α) := M.image fun z => (u, z)
 let C : Finset (α × α) := M.image fun z => (z, v)
 have hI : I = A ∪ B ∪ C := by
   ext ⟨a, b⟩
   simp only [I,A,B,C,M,𝓊,𝒝,𝒲, 𝒣,true_and,𝒳,𝒩,Prod.mk.injEq]
   constructor
   . rintro ⟨hab, hsw⟩
     by_cases hau : a = u
     . subst a
       by_cases hbv : b = v
       . left; left; exact ⟨rfl, hbv⟩
       . have hbne : b ≠ u := ne_of_gt hab
         rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hbne hbv] at hsw
         left; right; exact ⟨b, ⟨hab, hsw⟩, rfl, rfl⟩
     . by_cases hav : a = v
       . subst a
         have hbu : b ≠ u := ne_of_gt (huv.trans hab)
         have hbv : b ≠ v := ne_of_gt hab
         rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hbu hbv] at hsw
         exact absurd (huv.trans hab) (not_lt_of_gt hsw)
       . by_cases hbu : b = u
         . subst b
           rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hau hav] at hsw
           exact absurd (hab.trans huv) (not_lt_of_gt hsw)
         . by_cases hbv : b = v
           . subst b
             rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hau hav] at hsw
             right; exact ⟨a, ⟨hsw, hab⟩, rfl, rfl⟩
           . rw [Equiv.swap_apply_of_ne_of_ne hau hav,Equiv.swap_apply_of_ne_of_ne hbu hbv] at hsw
             exact absurd hab (not_lt_of_gt hsw)
   . rintro ((⟨rfl, rfl⟩ | ⟨z, ⟨hz1, hz2⟩, rfl, rfl⟩) | ⟨z, ⟨hz1, hz2⟩, rfl, rfl⟩)
     . exact ⟨huv, by simp [huv]⟩
     . exact ⟨hz1, by
         rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (ne_of_gt hz1) (ne_of_lt hz2)]
         exact hz2⟩
     . exact ⟨hz2, by
         rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (ne_of_gt hz1) (ne_of_lt hz2)]
         exact hz1⟩
 have hAB : Disjoint A B := by
   rw [𝒯]
   intro p hpA hpB
   simp only [A,𝒳] at hpA
   rcases 𝒩.1 hpB with ⟨z, hz, hzeq⟩
   have hzlt : z < v := (𝒝.1 hz).2.2
   rw [hpA] at hzeq
   exact ne_of_lt hzlt (Prod.mk.inj hzeq).2
 have hABC : Disjoint (A ∪ B) C := by
   rw [𝒯]
   intro p hpAB hpC
   rcases 𝒩.1 hpC with ⟨z, hz, hzeq⟩
   have hzgt : u < z := (𝒝.1 hz).2.1
   rcases 𝓊.1 hpAB with hpA | hpB
   . simp only [A,𝒳] at hpA
     rw [hpA] at hzeq
     exact ne_of_gt hzgt (Prod.mk.inj hzeq).1
   . rcases 𝒩.1 hpB with ⟨w, _, hweq⟩
     rw [<- hweq] at hzeq
     exact ne_of_gt hzgt (Prod.mk.inj hzeq).1
 have hcardB : B.card = M.card := 𝒽 M (fun _ _ h => (Prod.mk.inj h).2)
 have hcardC : C.card = M.card := 𝒽 M (fun _ _ h => (Prod.mk.inj h).1)
 have hcardI : I.card = 2 * M.card + 1 := by
   rw [hI,𝒾 hABC,𝒾 hAB, hcardB,hcardC]
   simp [A]
   omega
 change (-1 : ℚ) ^ I.card = -1
 rw [hcardI,pow_succ,pow_mul]
 norm_num
lemma invSign_univ_eq_sign {α : Type*} [Fintype α] [LinearOrder α] (π : Equiv.Perm α) :
   invSign π (𝒧 : Finset α) = ((Equiv.Perm.sign π : ℤ) : ℚ) := by
 induction π using Equiv.Perm.swap_induction_on with
 | one =>
   rw [invSign_one]
   simp
 | swap_mul f x y hxy ih =>
   rw [invSign_mul,Finset.image_univ_of_surjective f.surjective,invSign_swap_univ hxy,ih, map_mul,Equiv.Perm.sign_swap hxy]
   simp
lemma mem_iff_of_image_eq {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
   {S : Finset α} (hS : S.image σ = S) : ∀ x, σ x ∈ S ↔ x ∈ S := by
 intro x
 constructor
 . intro hx
   rw [<- hS] at hx
   rcases 𝒩.1 hx with ⟨y, hy, hyx⟩
   rwa [<- σ.injective hyx]
 . intro hx
   rw [<- hS]
   exact 𝓇 _ hx
lemma invSign_eq_sub {n : ℕ} (σ : Equiv.Perm (Fin n))
   {S : Finset (Fin n)} (hS : S.image σ = S) :
   invSign σ S = ((Equiv.Perm.sign (σ.subtypePerm (mem_iff_of_image_eq σ hS)) : ℤ) : ℚ) := by
 trans invSign (σ.subtypePerm (mem_iff_of_image_eq σ hS)) 𝒧
 . rw [invSign_eq_prod,invSign_eq_prod]
   symm
   refine Ħ (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
   . intro p hp
     have hlt : p.1 < p.2 := (𝒝.1 hp).2
     exact 𝒝.2 ⟨𝒲.2 ⟨p.1.property, p.2.property⟩, hlt⟩
   . intro p _ q _ heq
     exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
   . intro q hq
     rcases 𝒝.1 hq with ⟨hprod, hlt⟩
     rcases 𝒲.1 hprod with ⟨hq1, hq2⟩
     refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ?_, rfl⟩
     exact 𝒝.2 ⟨𝒲.2 ⟨𝒣 _, 𝒣 _⟩, hlt⟩
   . intro p _
     rfl
 . convert invSign_univ_eq_sign (σ.subtypePerm (mem_iff_of_image_eq σ hS))
def restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
   (hS : S.image σ = S) : Equiv.Perm (Fin n) :=
 Equiv.Perm.ofSubtype (σ.subtypePerm (mem_iff_of_image_eq σ hS))
lemma invSign_eq_sign_restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
   {S : Finset (Fin n)} (hS : S.image σ = S) :
   invSign σ S = ((Equiv.Perm.sign (restrictPerm σ S hS) : ℤ) : ℚ) := by
 rw [invSign_eq_sub σ hS,restrictPerm,Equiv.Perm.sign_ofSubtype]
lemma invSign_union_disjoint {n : ℕ} (σ : Equiv.Perm (Fin n))
   {A B : Finset (Fin n)} (hdisj : Disjoint A B) (hA : A.image σ = A) (hB : B.image σ = B) :
   invSign σ (A ∪ B) = invSign σ A * invSign σ B := by
 have hAB : (A ∪ B).image σ = A ∪ B := by rw [𝓽,hA,hB]
 rw [invSign_eq_sign_restrictPerm σ hAB,invSign_eq_sign_restrictPerm σ hA, invSign_eq_sign_restrictPerm σ hB]
 have hmul : restrictPerm σ (A ∪ B) hAB = restrictPerm σ A hA * restrictPerm σ B hB := by
   apply Equiv.Perm.ext
   intro x
   simp only [Equiv.Perm.mul_apply,restrictPerm]
   by_cases hxA : x ∈ A
   . have hxB : x ∉ B := 𝒯.1 hdisj hxA
     have hxAB : x ∈ A ∪ B := 𝓱 _ hxA
     rw [Equiv.Perm.ofSubtype_apply_of_mem _ hxAB,Equiv.Perm.ofSubtype_apply_of_not_mem _ hxB, Equiv.Perm.ofSubtype_apply_of_mem _ hxA]
     rfl
   . by_cases hxB : x ∈ B
     . have hσxB : σ x ∈ B := (mem_iff_of_image_eq σ hB x).2 hxB
       have hσxA : σ x ∉ A := 𝓅.1 hdisj hσxB
       have hxAB : x ∈ A ∪ B := 𝓴 _ hxB
       rw [Equiv.Perm.ofSubtype_apply_of_mem _ hxAB,Equiv.Perm.ofSubtype_apply_of_mem _ hxB]
       change σ x = Equiv.Perm.ofSubtype _ (σ x)
       rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hσxA]
     . have hxAB : x ∉ A ∪ B := by simp [hxA,hxB]
       rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hxAB,Equiv.Perm.ofSubtype_apply_of_not_mem _ hxB, Equiv.Perm.ofSubtype_apply_of_not_mem _ hxA]
 rw [hmul,map_mul]
 push_cast
 rfl
def Rmat (n k : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (SubK n k) (SubK n k) ℚ := 𝒿 fun T S => if T.val = S.val.image σ then invSign σ S.val else 0
lemma Rmat_one (n k : ℕ) : Rmat n k 1 = 1 := by
 ext T S
 simp only [Rmat,𝒤,𝓑,Equiv.Perm.coe_one,Finset.image_id]
 by_cases h : T = S
 . subst h
   simp [invSign_one]
 . have hne : T.val ≠ S.val := fun hv => h (Subtype.ext hv)
   simp [h,hne]
lemma Rmat_mul (n k : ℕ) (σ τ : Equiv.Perm (Fin n)) :
   Rmat n k (σ * τ) = Rmat n k σ * Rmat n k τ := by
 ext T S
 rw [𝒨]
 let U₀ : SubK n k := ⟨S.val.image τ, by rw [𝒽 _ τ.injective,S.property]⟩
 rw [𝒦 U₀]
 . simp only [Rmat,𝒤,U₀,↓reduceIte]
   have himg : (S.val.image τ).image σ = S.val.image (σ * τ) := by
     rw [𝕉]
     rfl
   rw [himg,invSign_mul]
   split_ifs <;> ring
 . intro U _ hU
   have hne : U.val ≠ S.val.image τ := fun hv => hU (Subtype.ext hv)
   simp [Rmat,hne]
 . intro h
   exact absurd (𝒣 U₀) h
lemma Rmat_transpose (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
   (Rmat n k σ)ᵀ = Rmat n k σ⁻¹ := by
 ext T S
 simp only [𝓘,Rmat,𝒤]
 have hiff : S.val = T.val.image σ ↔ T.val = S.val.image (σ⁻¹ : Equiv.Perm (Fin n)) := by
   constructor <;> intro h
   . rw [h,𝕉]
     simp
   . rw [h,𝕉]
     simp
 by_cases h : S.val = T.val.image σ
 . rw [if_pos h,if_pos (hiff.1 h)]
   have h1 := invSign_mul σ⁻¹ σ T.val
   rw [inv_mul_cancel,invSign_one,<- h] at h1
   have h2 := congrArg (· * invSign σ T.val) h1
   rw [one_mul,mul_assoc,invSign_sq,mul_one] at h2
   exact h2
 . rw [if_neg h,if_neg (fun h' => h (hiff.2 h'))]
noncomputable def polyOn {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
   Polynomial ℚ :=
 ∑ S ∈ U.powerset,
   if S.image σ = S then invSign σ S • (X : Polynomial ℚ) ^ S.card else 0
lemma polyOn_union_disjoint {n : ℕ} (σ : Equiv.Perm (Fin n))
   {A B : Finset (Fin n)} (hdisj : Disjoint A B) (hA : A.image σ = A) (hB : B.image σ = B) :
   polyOn σ (A ∪ B) = polyOn σ A * polyOn σ B := by
 unfold polyOn
 rw [𝔊]
 simp_rw [𝓍]
 rw [<- 𝕱]
 symm
 refine 𝕪 (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
 . intro p hp
   rcases 𝒲.1 hp with ⟨hp1, hp2⟩
   exact 𝒵.2 (𝖐 (𝒵.1 hp1)
     (𝒵.1 hp2))
 . intro p hp q hq heq
   rcases 𝒲.1 hp with ⟨hp1, hp2⟩
   rcases 𝒲.1 hq with ⟨hq1, hq2⟩
   have hp1A := 𝒵.1 hp1
   have hp2B := 𝒵.1 hp2
   have hq1A := 𝒵.1 hq1
   have hq2B := 𝒵.1 hq2
   have h1 : p.1 = q.1 := by
     ext x
     constructor <;> intro hx
     . have : x ∈ q.1 ∪ q.2 := heq ▸ 𝓱 _ hx
       rcases 𝓊.1 this with h | h
       . exact h
       . exact absurd (hq2B h) (𝒯.1 hdisj (hp1A hx))
     . have : x ∈ p.1 ∪ p.2 := heq.symm ▸ 𝓱 _ hx
       rcases 𝓊.1 this with h | h
       . exact h
       . exact absurd (hp2B h) (𝒯.1 hdisj (hq1A hx))
   have h2 : p.2 = q.2 := by
     ext x
     constructor <;> intro hx
     . have : x ∈ q.1 ∪ q.2 := heq ▸ 𝓴 _ hx
       rcases 𝓊.1 this with h | h
       . exact absurd (hq1A h) (𝓅.1 hdisj (hp2B hx))
       . exact h
     . have : x ∈ p.1 ∪ p.2 := heq.symm ▸ 𝓴 _ hx
       rcases 𝓊.1 this with h | h
       . exact absurd (hp1A h) (𝓅.1 hdisj (hq2B hx))
       . exact h
   exact Prod.ext h1 h2
 . intro S hS
   have hSUB := 𝒵.1 hS
   refine ⟨(S ∩ A, S ∩ B), 𝒲.2
     ⟨𝒵.2 𝔬, 𝒵.2 𝔬⟩, ?_⟩
   ext x
   simp only [𝓊,𝔈]
   constructor
   . rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
   . intro hxS
     rcases 𝓊.1 (hSUB hxS) with hxA | hxB
     . left; exact ⟨hxS, hxA⟩
     . right; exact ⟨hxS, hxB⟩
 . intro p hp
   rcases 𝒲.1 hp with ⟨hp1, hp2⟩
   have hp1A := 𝒵.1 hp1
   have hp2B := 𝒵.1 hp2
   have hdp : Disjoint p.1 p.2 := hdisj.mono hp1A hp2B
   have hiff : (p.1 ∪ p.2).image σ = p.1 ∪ p.2 ↔ p.1.image σ = p.1 /\ p.2.image σ = p.2 := by
     constructor
     . intro hU
       have h1 : p.1.image σ ⊆ A := (𝖒 hp1A).trans (le_of_eq hA)
       have h2 : p.2.image σ ⊆ B := (𝖒 hp2B).trans (le_of_eq hB)
       constructor
       . ext x
         constructor <;> intro hx
         . have hxU : x ∈ p.1 ∪ p.2 := by
             rw [<- hU,𝓽]
             exact 𝓱 _ hx
           rcases 𝓊.1 hxU with h | h
           . exact h
           . exact absurd (hp2B h) (𝒯.1 hdisj (h1 hx))
         . have hxU : x ∈ (p.1 ∪ p.2).image σ := hU.symm ▸ 𝓱 _ hx
           rw [𝓽] at hxU
           rcases 𝓊.1 hxU with h | h
           . exact h
           . exact absurd (h2 h) (𝒯.1 hdisj (hp1A hx))
       . ext x
         constructor <;> intro hx
         . have hxU : x ∈ p.1 ∪ p.2 := by
             rw [<- hU,𝓽]
             exact 𝓴 _ hx
           rcases 𝓊.1 hxU with h | h
           . exact absurd (hp1A h) (𝓅.1 hdisj (h2 hx))
           . exact h
         . have hxU : x ∈ (p.1 ∪ p.2).image σ := hU.symm ▸ 𝓴 _ hx
           rw [𝓽] at hxU
           rcases 𝓊.1 hxU with h | h
           . exact absurd (h1 h) (𝓅.1 hdisj (hp2B hx))
           . exact h
     . rintro ⟨h1, h2⟩
       rw [𝓽,h1,h2]
   by_cases h1 : p.1.image σ = p.1
   . by_cases h2 : p.2.image σ = p.2
     . have hU : (p.1 ∪ p.2).image σ = p.1 ∪ p.2 := hiff.2 ⟨h1, h2⟩
       rw [if_pos h1,if_pos h2,if_pos hU,invSign_union_disjoint σ hdp h1 h2, 𝒾 hdp,pow_add,smul_mul_smul_comm]
     . have hU : ¬ (p.1 ∪ p.2).image σ = p.1 ∪ p.2 := fun h => h2 (hiff.1 h).2
       rw [if_pos h1,if_neg h2,if_neg hU,mul_zero]
   . have hU : ¬ (p.1 ∪ p.2).image σ = p.1 ∪ p.2 := fun h => h1 (hiff.1 h).1
     rw [if_neg h1,if_neg hU,zero_mul]
lemma polyOn_biUnion {n : ℕ} {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm (Fin n))
   (s : Finset ι) (f : ι -> Finset (Fin n))
   (hdisj : (s : Set ι).PairwiseDisjoint f)
   (hinv : ∀ i ∈ s, (f i).image σ = f i) :
   polyOn σ (s.biUnion f) = ∏ i ∈ s, polyOn σ (f i) := by
 induction s using 𝔮 with
 | empty => simp [polyOn,invSign_empty]
 | insert a s has ih =>
   rw [𝕢,Ė has]
   have ha : (f a).image σ = f a := hinv a (𝓂 _ _)
   have hs_inv : ∀ i ∈ s, (f i).image σ = f i :=
     fun i hi => hinv i (𝓜 hi)
   have hdisj_s : (s : Set ι).PairwiseDisjoint f := hdisj.subset (𝕰 _ _)
   have hbi_inv : (s.biUnion f).image σ = s.biUnion f := by
     ext y
     simp only [𝒩,𝔙]
     constructor
     . rintro ⟨x, ⟨i, hi, hxi⟩, rfl⟩
       exact ⟨i, hi, hs_inv i hi ▸ 𝓇 σ hxi⟩
     . rintro ⟨i, hi, hyi⟩
       rw [<- hs_inv i hi] at hyi
       rcases 𝒩.1 hyi with ⟨x, hxi, rfl⟩
       exact ⟨x, ⟨i, hi, hxi⟩, rfl⟩
   have hdisj_a : Disjoint (f a) (s.biUnion f) := by
     rw [𝖃]
     intro i hi
     exact hdisj (𝓂 _ _) (𝓜 hi) (fun h => has (h ▸ hi))
   rw [polyOn_union_disjoint σ hdisj_a ha hbi_inv,ih hdisj_s hs_inv]
lemma cycle_zpow_agree {n : ℕ} (σ c : Equiv.Perm (Fin n))
   (hagree : ∀ a ∈ c.support, c a = σ a) {x : Fin n} (hx : x ∈ c.support) :
   ∀ i : ℤ, (c ^ i) x ∈ c.support /\ (c ^ i) x = (σ ^ i) x := by
 have hinv_mem : ∀ a ∈ c.support, c⁻¹ a ∈ c.support := by
   intro a ha
   rw [Equiv.Perm.mem_support] at ha ⊢
   intro h
   apply ha
   have h2 := congrArg c h
   simpa using h2
 have hinv_agree : ∀ a ∈ c.support, c⁻¹ a = σ⁻¹ a := by
   intro a ha
   have h1 : σ (c⁻¹ a) = a := by
     rw [<- hagree (c⁻¹ a) (hinv_mem a ha)]
     exact c.apply_symm_apply a
   have h2 := congrArg (⇑(σ⁻¹ : Equiv.Perm (Fin n))) h1
   simpa using h2
 have hstep_mem : ∀ a ∈ c.support, c a ∈ c.support := by
   intro a ha
   rw [Equiv.Perm.mem_support] at ha ⊢
   intro h
   exact ha (c.injective h)
 intro i
 induction i using 𝕀 with
 | zero => simp [hx]
 | succ k ih =>
   rcases ih with ⟨hm, heq⟩
   have h1 : (c ^ ((k : ℤ) + 1)) x = c ((c ^ (k : ℤ)) x) := by rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
   have h2 : (σ ^ ((k : ℤ) + 1)) x = σ ((σ ^ (k : ℤ)) x) := by rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
   rw [h1,h2]
   exact ⟨hstep_mem _ hm, by rw [hagree _ hm,heq]⟩
 | pred k ih =>
   rcases ih with ⟨hm, heq⟩
   have h1 : (c ^ (-(k : ℤ) - 1)) x = c⁻¹ ((c ^ (-(k : ℤ))) x) := by rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
   have h2 : (σ ^ (-(k : ℤ) - 1)) x = σ⁻¹ ((σ ^ (-(k : ℤ))) x) := by rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
   rw [h1,h2]
   exact ⟨hinv_mem _ hm, by rw [hinv_agree _ hm,heq]⟩
lemma polyOn_cycle {n : ℕ} (σ c : Equiv.Perm (Fin n))
   (hc : c ∈ σ.cycleFactorsFinset) :
   polyOn σ c.support = (1 : Polynomial ℚ) - (-X) ^ c.support.card := by
 rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc with ⟨hcyc, hagree⟩
 have hsupp_inv : c.support.image σ = c.support := by
   ext x
   simp only [𝒩,Equiv.Perm.mem_support]
   constructor
   . rintro ⟨a, ha, rfl⟩
     rw [<- hagree a (Equiv.Perm.mem_support.2 ha)]
     intro h
     exact ha (c.injective h)
   . intro hx
     have hinv_ne : c (c⁻¹ x) ≠ c⁻¹ x := by
       intro h
       apply hx
       have h2 := congrArg c h
       simpa using h2
     refine ⟨c⁻¹ x, hinv_ne, ?_⟩
     rw [<- hagree (c⁻¹ x) (Equiv.Perm.mem_support.2 hinv_ne)]
     exact c.apply_symm_apply x
 have honly : ∀ S ∈ c.support.powerset, S.image σ = S -> S = ∅ \/ S = c.support := by
   intro S hS hSinv
   have hSsub : S ⊆ c.support := 𝒵.1 hS
   by_cases hne : S.Nonempty
   . right
     apply 𝔱 hSsub
     intro y hy
     rcases hne with ⟨x, hx⟩
     have hxC : x ∈ c.support := hSsub hx
     have hsc : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.1 hxC) (Equiv.Perm.mem_support.1 hy)
     rcases hsc with ⟨i, rfl⟩
     have hmem := mem_iff_of_image_eq σ hSinv
     have hzpow_mem : ∀ j : ℤ, (σ ^ j) x ∈ S := by
       intro j
       induction j using 𝕀 with
       | zero => simpa using hx
       | succ k ih =>
         rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
         exact (hmem _).2 ih
       | pred k ih =>
         rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,Equiv.Perm.mul_apply]
         exact (hmem _).1 (by simpa using ih)
     rw [(cycle_zpow_agree σ c hagree hxC i).2]
     exact hzpow_mem i
   . left
     exact Finset.not_nonempty_iff_eq_empty.1 hne
 have hCne : c.support ≠ ∅ := by
   rcases hcyc with ⟨x, hx, _⟩
   exact 𝔜.ne_empty ⟨x, Equiv.Perm.mem_support.2 hx⟩
 unfold polyOn
 have hsub_pair : ({∅, c.support} : Finset (Finset (Fin n))) ⊆ c.support.powerset := by
   intro S hS
   simp only [𝓁,𝒳] at hS
   rcases hS with rfl | rfl
   . exact Finset.empty_mem_powerset _
   . exact Finset.mem_powerset_self _
 rw [<- 𝕶 hsub_pair]
 . rw [𝖄 hCne.symm]
   have hemp : (∅ : Finset (Fin n)).image σ = ∅ := by simp
   rw [if_pos hemp,if_pos hsupp_inv,invSign_empty]
   have hrestr : restrictPerm σ c.support hsupp_inv = c := by
     apply Equiv.Perm.ext
     intro x
     simp only [restrictPerm]
     by_cases hx : x ∈ c.support
     . rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
       exact (hagree x hx).symm
     . rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
       by_contra hne
       exact hx (Equiv.Perm.mem_support.2 (Ne.symm hne))
   rw [invSign_eq_sign_restrictPerm σ hsupp_inv,hrestr,hcyc.sign]
   simp only [𝕺,pow_zero,one_smul,Units.val_neg,Units.val_pow_eq_pow_val, Units.val_one,𝖂,𝖁,𝔹,neg_smul, smul_eq_C_mul,map_pow,map_neg,map_one]
   rw [<- neg_pow,sub_eq_add_neg]
 . intro S hS hnot
   split_ifs with hinv
   . exfalso
     apply hnot
     simp only [𝓁,𝒳]
     exact honly S hS hinv
   . rfl
lemma polyOn_fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx : σ x = x) :
   polyOn σ {x} = (1 : Polynomial ℚ) + X := by
 unfold polyOn
 have hpow : ({x} : Finset (Fin n)).powerset = {∅, {x}} := by
   ext S
   simp [Finset.subset_singleton_iff]
 rw [hpow,𝖄 (Finset.singleton_ne_empty x).symm]
 have h1 : (∅ : Finset (Fin n)).image σ = ∅ := by simp
 have h2 : ({x} : Finset (Fin n)).image σ = {x} := by simp [hx]
 have hs1 : invSign σ (∅ : Finset (Fin n)) = 1 := by simp [invSign,invCount]
 have hs2 : invSign σ ({x} : Finset (Fin n)) = 1 := by
   rw [invSign_eq_prod]
   refine 𝕈 fun p hp => ?_
   rcases 𝒝.1 hp with ⟨hprod, hlt⟩
   rcases 𝒲.1 hprod with ⟨hp1, hp2⟩
   rw [𝒳.1 hp1,𝒳.1 hp2] at hlt
   exact absurd hlt (lt_irrefl _)
 rw [if_pos h1,if_pos h2,hs1,hs2]
 simp
lemma cycleFactors_support_pairwiseDisjoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
   (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support := by
 intro c₁ hc₁ c₂ hc₂ hne
 change Disjoint c₁.support c₂.support
 rw [𝒯]
 intro x hx₁ hx₂
 apply hne
 rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc₁ with ⟨hcyc₁, hag₁⟩
 rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc₂ with ⟨hcyc₂, hag₂⟩
 have hsub : ∀ d₁ d₂ : Equiv.Perm (Fin n), d₁.IsCycle -> (∀ a ∈ d₁.support, d₁ a = σ a) →
     (∀ a ∈ d₂.support, d₂ a = σ a) →
     x ∈ d₁.support -> x ∈ d₂.support -> d₁.support ⊆ d₂.support := by
   intro d₁ d₂ hd₁ ha₁ ha₂ hxd₁ hxd₂ y hy
   rcases hd₁.sameCycle (Equiv.Perm.mem_support.1 hxd₁) (Equiv.Perm.mem_support.1 hy) with ⟨i, rfl⟩
   have h1 := (cycle_zpow_agree σ d₁ ha₁ hxd₁ i).2
   have h2 := cycle_zpow_agree σ d₂ ha₂ hxd₂ i
   rw [h1,<- h2.2]
   exact h2.1
 have hsupp_eq : c₁.support = c₂.support := 𝔱 (hsub c₁ c₂ hcyc₁ hag₁ hag₂ hx₁ hx₂)
     (hsub c₂ c₁ hcyc₂ hag₂ hag₁ hx₂ hx₁)
 ext y
 by_cases hy : y ∈ c₁.support
 . have hy₂ : y ∈ c₂.support := hsupp_eq ▸ hy
   rw [hag₁ y hy,hag₂ y hy₂]
 . have hy₂ : y ∉ c₂.support := hsupp_eq ▸ hy
   have h1 : c₁ y = y := by by_contra h; exact hy (Equiv.Perm.mem_support.2 h)
   have h2 : c₂ y = y := by by_contra h; exact hy₂ (Equiv.Perm.mem_support.2 h)
   rw [h1,h2]
lemma support_eq_biUnion_cycleFactors {n : ℕ} (σ : Equiv.Perm (Fin n)) :
   σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
 have hsub : σ.cycleFactorsFinset.biUnion Equiv.Perm.support ⊆ σ.support := by
   intro x hx
   rcases 𝔙.1 hx with ⟨c, hc, hxc⟩
   rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc with ⟨_, hag⟩
   rw [Equiv.Perm.mem_support,<- hag x hxc]
   exact Equiv.Perm.mem_support.1 hxc
 have hcard : (σ.cycleFactorsFinset.biUnion Equiv.Perm.support).card = σ.support.card := by
   rw [Ē (cycleFactors_support_pairwiseDisjoint σ),<- Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def]
   rfl
 exact (𝓰 hsub (le_of_eq hcard.symm)).symm
lemma polyOn_F {n : ℕ} (σ : Equiv.Perm (Fin n)) :
   polyOn σ 𝒧 = (F_poly (permPart σ)).map (𝒻 ℚ) := by
 have huniv : (𝒧 : Finset (Fin n)) = σ.support ∪ σ.supportᶜ := by ext x; simp
 have hsupp_inv : σ.support.image σ = σ.support := by
   ext x
   simp only [𝒩,Equiv.Perm.mem_support]
   constructor
   . rintro ⟨a, ha, rfl⟩
     intro h; exact ha (σ.injective h)
   . intro hx
     refine ⟨σ⁻¹ x, ?_, by simp⟩
     intro h; apply hx; have h2 := congrArg σ h; simpa using h2
 have hcompl_inv : σ.supportᶜ.image σ = σ.supportᶜ := by
   ext x
   simp only [𝒩,𝓒,Equiv.Perm.mem_support,not_not]
   constructor
   . rintro ⟨a, ha, rfl⟩; rw [ha]; exact ha
   . intro hx; exact ⟨x, hx, hx⟩
 rw [huniv,polyOn_union_disjoint σ disjoint_compl_right hsupp_inv hcompl_inv]
 have h1 : polyOn σ σ.support = ∏ c ∈ σ.cycleFactorsFinset, ((1 : Polynomial ℚ) - (-X) ^ c.support.card) := by
   rw [support_eq_biUnion_cycleFactors σ,polyOn_biUnion σ _ _ (cycleFactors_support_pairwiseDisjoint σ)]
   . refine 𝕷 rfl fun c hc => polyOn_cycle σ c hc
   . intro c hc
     rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc with ⟨_, hag⟩
     ext x
     simp only [𝒩,Equiv.Perm.mem_support]
     constructor
     . rintro ⟨a, ha, rfl⟩
       rw [<- hag a (Equiv.Perm.mem_support.2 ha)]
       intro h; exact ha (c.injective h)
     . intro hx
       have hinv_ne : c (c⁻¹ x) ≠ c⁻¹ x := by intro h; apply hx; have h2 := congrArg c h; simpa using h2
       refine ⟨c⁻¹ x, hinv_ne, ?_⟩
       rw [<- hag (c⁻¹ x) (Equiv.Perm.mem_support.2 hinv_ne)]
       exact c.apply_symm_apply x
 have h2 : polyOn σ σ.supportᶜ = ((1 : Polynomial ℚ) + X) ^ (n - σ.support.card) := by
   have hbi : σ.supportᶜ = σ.supportᶜ.biUnion (fun x => ({x} : Finset (Fin n))) := by ext x; simp
   conv_lhs => rw [hbi]
   rw [polyOn_biUnion σ σ.supportᶜ (fun x => {x})]
   . have hprod : (∏ x ∈ σ.supportᶜ, polyOn σ {x}) = ∏ _x ∈ σ.supportᶜ, ((1 : Polynomial ℚ) + X) := by
       refine 𝕷 rfl fun x hx => ?_
       have hfix : σ x = x := by
         simp only [𝓒,Equiv.Perm.mem_support,not_not] at hx
         exact hx
       exact polyOn_fixed σ hfix
     rw [hprod,𝕓,𝔐,𝒷]
   . intro x _ y _ hxy
     exact 𝖓.2 hxy
   . intro x hx
     simp only [𝓒,Equiv.Perm.mem_support,not_not] at hx
     simp [hx]
 rw [h1,h2]
 unfold F_poly
 rw [pp_parts,𝕔,Multiset.prod_add,𝔇]
 congr 1
 . rw [Equiv.Perm.cycleType_def]
   have hmap_prod : ∀ s : Multiset (Polynomial ℤ), s.prod.map (𝒻 ℚ) = (s.map (map (𝒻 ℚ))).prod := by
     intro s
     induction s using 𝓺 with
     | empty => simp
     | cons p s ih => rw [𝓌,𝔇,𝓔, 𝓌,ih]
   change (∏ c ∈ σ.cycleFactorsFinset, ((1 : Polynomial ℚ) - (-X) ^ c.support.card)) = (((σ.cycleFactorsFinset.val.map (fun c : Equiv.Perm (Fin n) => c.support.card)).map
       fun a => (1 : Polynomial ℤ) - (-X) ^ a).prod).map (𝒻 ℚ)
   rw [𝓣,hmap_prod,𝓣]
   change (σ.cycleFactorsFinset.val.map
       fun c : Equiv.Perm (Fin n) => (1 : Polynomial ℚ) - (-X) ^ c.support.card).prod = _
   congr 1
   refine 𝕃 rfl fun c _ => ?_
   simp
 . rw [𝖘,𝖏,𝕬]
   congr 1
   simp
lemma tr_Rmat_F {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) :
   𝓄 (Rmat n k σ) = ((F_poly (permPart σ)).coeff k : ℚ) := by
 have hpoly := congrArg (fun p => p.coeff k) (polyOn_F σ)
 rw [coeff_map,𝔲] at hpoly
 dsimp only at hpoly
 rw [<- hpoly]
 unfold polyOn 𝓄 𝖀 Rmat
 simp only [𝒤,finsetSum_coeff]
 have hterm : ∀ S : Finset (Fin n), (if S.image σ = S then invSign σ S • (X : Polynomial ℚ) ^ S.card else 0).coeff k =
       if S.card = k then (if S = S.image σ then invSign σ S else 0) else 0 := by
   intro S
   by_cases hinv : S.image σ = S
   . rw [if_pos hinv,if_pos hinv.symm,coeff_smul,coeff_X_pow]
     by_cases hcard : S.card = k
     . simp [hcard]
     . simp [hcard,Ne.symm hcard]
   . have hinv' : S ≠ S.image σ := fun h => hinv h.symm
     rw [if_neg hinv,if_neg hinv']
     simp
 simp_rw [hterm]
 rw [Ď]
 have hrhs : ∑ S : Finset (Fin n), (if S.card = k then if S = S.image σ then invSign σ S else 0 else 0) = ∑ S ∈ (𝒧 : Finset (Finset (Fin n))).filter (fun S => S.card = k), (if S = S.image σ then invSign σ S else 0) := (𝓳 (fun S : Finset (Fin n) => S.card = k) _).symm
 rw [hrhs]
 refine 𝕪 (fun S _ => S.val) ?_ ?_ ?_ ?_
 . intro S _
   exact 𝒝.2 ⟨𝒣 _, S.property⟩
 . intro S₁ _ S₂ _ h
   exact Subtype.ext h
 . intro S hS
   exact ⟨⟨S, (𝒝.1 hS).2⟩, 𝒣 _, rfl⟩
 . intro S _
   rfl
def posIn {n : ℕ} (S : Finset (Fin n)) (x : Fin n) : ℕ := (S.filter (· < x)).card
lemma posIn_insert_self {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
   posIn (insert x S) x = posIn S x := by
 unfold posIn
 congr 1
 ext y
 simp only [𝒝,𝓁]
 constructor
 . rintro ⟨rfl | hy, hlt⟩
   . exact absurd hlt (lt_irrefl _)
   . exact ⟨hy, hlt⟩
 . rintro ⟨hy, hlt⟩
   exact ⟨Or.inr hy, hlt⟩
lemma posIn_erase_of_lt {n : ℕ} {S : Finset (Fin n)} {x y : Fin n}
   (hx : x ∈ S) (hxy : x < y) :
   posIn S y = posIn (S.erase x) y + 1 := by
 unfold posIn
 have hxmem : x ∈ S.filter (· < y) := 𝒝.2 ⟨hx, hxy⟩
 have heq : (S.erase x).filter (· < y) = (S.filter (· < y)).erase x := by ext z; simp [and_assoc]
 rw [heq,𝔁 hxmem]
 have hpos : 1 <= (S.filter (· < y)).card := Finset.one_le_card.2 ⟨x, hxmem⟩
 omega
lemma posIn_erase_of_gt {n : ℕ} {S : Finset (Fin n)} {x y : Fin n} (hxy : y < x) :
   posIn (S.erase x) y = posIn S y := by
 unfold posIn
 congr 1
 ext z
 simp only [𝒝,𝓖]
 constructor
 . rintro ⟨⟨_, hz⟩, hlt⟩; exact ⟨hz, hlt⟩
 . rintro ⟨hz, hlt⟩
   exact ⟨⟨ne_of_lt (hlt.trans hxy), hz⟩, hlt⟩
def dMat (n k : ℕ) : Matrix (SubK n k) (SubK n (k + 1)) ℚ := 𝒿 fun S T => ∑ x ∈ T.val, if T.val.erase x = S.val then (-1 : ℚ) ^ posIn T.val x else 0
def wMat (n k : ℕ) : Matrix (SubK n (k + 1)) (SubK n k) ℚ := (dMat n k)ᵀ
lemma erase_eq_unique {n : ℕ} {T S : Finset (Fin n)} {x y : Fin n}
   (hx : x ∈ T) (_hy : y ∈ T) (h1 : T.erase x = S) (h2 : T.erase y = S) : x = y := by
 by_contra hxy
 have hx2 : x ∈ T.erase y := 𝓖.2 ⟨hxy, hx⟩
 rw [h2,<- h1] at hx2
 simp at hx2
lemma dMat_apply_of_erase {n k : ℕ} {S : SubK n k} {T : SubK n (k + 1)} {x : Fin n}
   (hx : x ∈ T.val) (h : T.val.erase x = S.val) :
   dMat n k S T = (-1 : ℚ) ^ posIn T.val x := by
 unfold dMat
 simp only [𝒤]
 rw [𝒦 x]
 . simp [h]
 . intro y hy hyx
   rw [if_neg]
   intro heq
   exact hyx (erase_eq_unique hy hx heq h)
 . intro hnx; exact absurd hx hnx
lemma dMat_apply_eq_zero_of_not_subset {n k : ℕ} {S : SubK n k} {T : SubK n (k + 1)}
   (h : ¬ S.val ⊆ T.val) : dMat n k S T = 0 := by
 unfold dMat
 simp only [𝒤]
 refine 𝒬 fun x _ => ?_
 rw [if_neg]
 intro heq
 apply h
 rw [<- heq]
 exact đ x T.val
lemma dMat_mul_dMat (n k : ℕ) : dMat n k * dMat n (k + 1) = 0 := by
 ext S U
 rw [𝒨,Matrix.zero_apply]
 by_cases hsub : S.val ⊆ U.val
 . have hdiff_card : (U.val \ S.val).card = 2 := by
     rw [card_sdiff_sub hsub,U.property,S.property]
     omega
   obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.1 hdiff_card
   have haU : a ∈ U.val := (𝒥.1 (hdiff ▸ 𝓂 a {b})).1
   have hbU : b ∈ U.val := (𝒥.1 (hdiff ▸ 𝓜 (𝒭 b))).1
   have haS : a ∉ S.val := (𝒥.1 (hdiff ▸ 𝓂 a {b})).2
   have hbS : b ∉ S.val := (𝒥.1 (hdiff ▸ 𝓜 (𝒭 b))).2
   let T₁ : SubK n (k + 1) := ⟨U.val.erase a, by rw [𝔁 haU,U.property]; omega⟩
   let T₂ : SubK n (k + 1) := ⟨U.val.erase b, by rw [𝔁                        hbU,U.property]; omega⟩
   have hTne : T₁ ≠ T₂ := by
     intro heq
     have hval : U.val.erase a = U.val.erase b := congrArg Subtype.val heq
     have : b ∈ U.val.erase a := 𝓖.2 ⟨Ne.symm hab, hbU⟩
     rw [hval] at this
     simp at this
   have hT₁_er : T₁.val.erase b = S.val := by
     ext z
     simp only [T₁,𝓖]
     constructor
     . rintro ⟨hzb, hza, hzU⟩
       by_contra hzS
       have : z ∈ U.val \ S.val := 𝒥.2 ⟨hzU, hzS⟩
       rw [hdiff] at this
       simp [hza,hzb] at this
     . intro hzS
       exact ⟨fun h => hbS (h ▸ hzS), fun h => haS (h ▸ hzS), hsub hzS⟩
   have hT₂_er : T₂.val.erase a = S.val := by
     ext z
     simp only [T₂,𝓖]
     constructor
     . rintro ⟨hza, hzb, hzU⟩
       by_contra hzS
       have : z ∈ U.val \ S.val := 𝒥.2 ⟨hzU, hzS⟩
       rw [hdiff] at this
       simp [hza,hzb] at this
     . intro hzS
       exact ⟨fun h => haS (h ▸ hzS), fun h => hbS (h ▸ hzS), hsub hzS⟩
   have hsub_pair : ({T₁, T₂} : Finset (SubK n (k + 1))) ⊆ 𝒧 := 𝔴 _
   rw [<- 𝕶 hsub_pair]
   . rw [𝖄 hTne]
     have hbT₁ : b ∈ T₁.val := 𝓖.2 ⟨Ne.symm hab, hbU⟩
     have haT₂ : a ∈ T₂.val := 𝓖.2 ⟨hab, haU⟩
     rw [dMat_apply_of_erase hbT₁ hT₁_er,dMat_apply_of_erase haU (rfl : U.val.erase a = T₁.val), dMat_apply_of_erase haT₂ hT₂_er,dMat_apply_of_erase hbU (rfl : U.val.erase b = T₂.val)]
     rcases lt_or_gt_of_ne hab with hlt | hgt
     . have h1 : posIn U.val b = posIn T₁.val b + 1 := posIn_erase_of_lt haU hlt
       have h2 : posIn T₂.val a = posIn U.val a := posIn_erase_of_gt hlt
       rw [h1,h2]
       simp [pow_succ]
       ring
     . have h1 : posIn T₁.val b = posIn U.val b := posIn_erase_of_gt hgt
       have h2 : posIn U.val a = posIn T₂.val a + 1 := posIn_erase_of_lt hbU hgt
       rw [h1,h2]
       simp [pow_succ]
       ring
   . intro T _ hnot
     by_cases hST : S.val ⊆ T.val
     . by_cases hTU : T.val ⊆ U.val
       . exfalso
         apply hnot
         have hdiffT : (U.val \ T.val).card = 1 := by rw [card_sdiff_sub hTU,U.property,T.property]; omega
         obtain ⟨c, hc⟩ := 𝓏.1 hdiffT
         have hcU : c ∈ U.val := (𝒥.1                (hc ▸ 𝒭                         c)).1
         have hcT : c ∉ T.val := (𝒥.1 (hc ▸ 𝒭 c)).2
         have hcS : c ∉ S.val := fun h => hcT (hST h)
         have hcUS : c ∈ U.val \ S.val := 𝒥.2 ⟨hcU, hcS⟩
         rw [hdiff] at hcUS
         have hTeq : T.val = U.val.erase c := by
           ext z
           simp only [𝓖]
           constructor
           . intro hzT
             exact ⟨fun h => hcT (h ▸ hzT), hTU hzT⟩
           . rintro ⟨hzc, hzU⟩
             by_contra hzT
             have : z ∈ U.val \ T.val := 𝒥.2 ⟨hzU, hzT⟩
             rw [hc] at this
             exact hzc (𝒳.1 this)
         simp only [𝓁,𝒳] at hcUS ⊢
         rcases hcUS with rfl | rfl
         . left; exact Subtype.ext hTeq
         . right; exact Subtype.ext hTeq
       . rw [dMat_apply_eq_zero_of_not_subset hTU,mul_zero]
     . rw [dMat_apply_eq_zero_of_not_subset hST,zero_mul]
 . refine 𝒬 fun T _ => ?_
   by_cases hST : S.val ⊆ T.val
   . have hTU : ¬ T.val ⊆ U.val := fun h => hsub (hST.trans h)
     rw [dMat_apply_eq_zero_of_not_subset hTU,mul_zero]
   . rw [dMat_apply_eq_zero_of_not_subset hST,zero_mul]
lemma dMat_mul_wMat_zero (n : ℕ) :
   dMat n 0 * wMat n 0 = (n : ℚ) • (1 : Matrix (SubK n 0) (SubK n 0) ℚ) := by
 ext S₁ S₂
 have h1 : S₁.val = ∅ := 𝓦.1 S₁.property
 have h2 : S₂.val = ∅ := 𝓦.1 S₂.property
 have h12 : S₁ = S₂ := Subtype.ext (h1.trans h2.symm)
 subst h12
 rw [𝒨,𝕑,Matrix.one_apply_eq,smul_eq_mul,mul_one]
 have hterm : ∀ T : SubK n 1, dMat n 0 S₁ T * wMat n 0 T S₁ = 1 := by
   intro T
   obtain ⟨x, hx⟩ := 𝓏.1 T.property
   have hxT : x ∈ T.val := hx ▸ 𝒭 x
   have her : T.val.erase x = S₁.val := by rw [hx,h1]; simp
   rw [wMat,𝓘,dMat_apply_of_erase hxT her]
   rw [<- pow_add,<- two_mul,pow_mul]
   norm_num
 simp_rw [hterm]
 rw [𝓃,𝓙,nsmul_eq_mul,mul_one]
 have hcard : 𝒪 (SubK n 1) = n := by
   let e : SubK n 1 ≃ Fin n :=
     { toFun := fun T => (𝓏.1 T.property).choose
       invFun := fun x => ⟨{x}, 𝓼 x⟩
       left_inv := fun T => by
         apply Subtype.ext
         exact (𝓏.1 T.property).choose_spec.symm
       right_inv := fun x => by
         have h := (𝓏.1 (𝓼 x)).choose_spec
         have : ({x} : Finset (Fin n)) = {(𝓏.1 (𝓼 x)).choose} := h
         exact (𝖍 this).symm }
   rw [𝒼 e,𝒷]
 exact_mod_cast hcard
lemma laplacian_succ (n k : ℕ) :
   dMat n (k + 1) * wMat n (k + 1) + wMat n k * dMat n k = (n : ℚ) • (1 : Matrix (SubK n (k + 1)) (SubK n (k + 1)) ℚ) := by
 ext S₁ S₂
 rw [Matrix.add_apply,𝒨,𝒨,𝕑,𝓑]
 by_cases hEq : S₁ = S₂
 . subst hEq
   rw [if_pos rfl,smul_eq_mul,mul_one]
   have hup : (∑ T : SubK n (k + 2), dMat n (k + 1) S₁ T * wMat n (k + 1) T S₁) = ((S₁.valᶜ).card : ℚ) := by
     have hterm : ∀ T : SubK n (k + 2), dMat n (k + 1) S₁ T * wMat n (k + 1) T S₁ = if S₁.val ⊆ T.val then 1 else 0 := by
       intro T
       rw [wMat,𝓘]
       by_cases hsub : S₁.val ⊆ T.val
       . rw [if_pos hsub]
         have hd : (T.val \ S₁.val).card = 1 := by rw [card_sdiff_sub hsub,T.property,S₁.property]; omega
         obtain ⟨x, hx⟩ := 𝓏.1 hd
         have hxT : x ∈ T.val := (𝒥.1                (hx ▸ 𝒭                         x)).1
         have hxS : x ∉ S₁.val := (𝒥.1 (hx ▸ 𝒭 x)).2
         have her : T.val.erase x = S₁.val := by
           ext z
           simp only [𝓖]
           constructor
           . rintro ⟨hzx, hzT⟩
             by_contra hzS
             have : z ∈ T.val \ S₁.val := 𝒥.2 ⟨hzT, hzS⟩
             rw [hx] at this
             exact hzx (𝒳.1 this)
           . intro hzS
             exact ⟨fun h => hxS (h ▸ hzS), hsub hzS⟩
         rw [dMat_apply_of_erase hxT her,<- pow_add,<- two_mul,pow_mul]
         norm_num
       . rw [if_neg hsub,dMat_apply_eq_zero_of_not_subset hsub,mul_zero]
     simp_rw [hterm]
     rw [<- 𝓳,𝓃,nsmul_eq_mul,mul_one]
     congr 1
     symm
     refine 𝓷
       (fun x (hx : x ∈ S₁.valᶜ) =>
         (⟨insert x S₁.val, by
           have hnx : x ∉ S₁.val := 𝓒.1 hx
           simp [hnx,S₁.property]⟩ : SubK n (k + 2)))
       ?_ ?_ ?_
     . intro x _
       exact 𝒝.2 ⟨𝒣 _, 𝕰 _ _⟩
     . intro x hx y _ hxy
       have hnx : x ∉ S₁.val := 𝓒.1 hx
       have hval : insert x S₁.val = insert y S₁.val := congrArg Subtype.val hxy
       have : x ∈ insert y S₁.val := hval ▸ 𝓂 x S₁.val
       rcases 𝓁.1 this with h | h
       . exact h
       . exact absurd h hnx
     . intro T hT
       have hsub : S₁.val ⊆ T.val := (𝒝.1 hT).2
       have hd : (T.val \ S₁.val).card = 1 := by rw [card_sdiff_sub hsub,T.property,S₁.property]; omega
       obtain ⟨x, hx⟩ := 𝓏.1 hd
       have hxT : x ∈ T.val := (𝒥.1                (hx ▸ 𝒭                         x)).1
       have hxS : x ∉ S₁.val := (𝒥.1 (hx ▸ 𝒭 x)).2
       refine ⟨x, 𝓒.2 hxS, Subtype.ext ?_⟩
       ext z
       simp only [𝓁]
       constructor
       . rintro (rfl | hzS)
         . exact hxT
         . exact hsub hzS
       . intro hzT
         by_cases hzS : z ∈ S₁.val
         . exact Or.inr hzS
         . left
           have : z ∈ T.val \ S₁.val := 𝒥.2 ⟨hzT, hzS⟩
           rw [hx] at this
           exact 𝒳.1 this
   have hdown : (∑ R : SubK n k, wMat n k S₁ R * dMat n k R S₁) = (S₁.val.card : ℚ) := by
     have hterm : ∀ R : SubK n k, wMat n k S₁ R * dMat n k R S₁ = if R.val ⊆ S₁.val then 1 else 0 := by
       intro R
       rw [wMat,𝓘]
       by_cases hsub : R.val ⊆ S₁.val
       . rw [if_pos hsub]
         have hd : (S₁.val \ R.val).card = 1 := by rw [card_sdiff_sub hsub,S₁.property,R.property]; omega
         obtain ⟨x, hx⟩ := 𝓏.1 hd
         have hxS : x ∈ S₁.val := (𝒥.1                (hx ▸ 𝒭                         x)).1
         have hxR : x ∉ R.val := (𝒥.1 (hx ▸ 𝒭 x)).2
         have her : S₁.val.erase x = R.val := by
           ext z
           simp only [𝓖]
           constructor
           . rintro ⟨hzx, hzS⟩
             by_contra hzR
             have : z ∈ S₁.val \ R.val := 𝒥.2 ⟨hzS, hzR⟩
             rw [hx] at this
             exact hzx (𝒳.1 this)
           . intro hzR
             exact ⟨fun h => hxR (h ▸ hzR), hsub hzR⟩
         rw [dMat_apply_of_erase hxS her,<- pow_add,<- two_mul,pow_mul]
         norm_num
       . rw [if_neg hsub,dMat_apply_eq_zero_of_not_subset hsub,mul_zero]
     simp_rw [hterm]
     rw [<- 𝓳,𝓃,nsmul_eq_mul,mul_one]
     congr 1
     symm
     refine 𝓷
       (fun x (hx : x ∈ S₁.val) => (⟨S₁.val.erase x, by rw [𝔁 hx,S₁.property]; omega⟩ : SubK n k))
       ?_ ?_ ?_
     . intro x _
       exact 𝒝.2 ⟨𝒣 _, đ _ _⟩
     . intro x hx y hy hxy
       exact erase_eq_unique hx hy (congrArg Subtype.val hxy) rfl
     . intro R hR
       have hsub : R.val ⊆ S₁.val := (𝒝.1 hR).2
       have hd : (S₁.val \ R.val).card = 1 := by rw [card_sdiff_sub hsub,S₁.property,R.property]; omega
       obtain ⟨x, hx⟩ := 𝓏.1 hd
       have hxS : x ∈ S₁.val := (𝒥.1                (hx ▸ 𝒭                         x)).1
       have hxR : x ∉ R.val := (𝒥.1 (hx ▸ 𝒭 x)).2
       refine ⟨x, hxS, Subtype.ext ?_⟩
       ext z
       simp only [𝓖]
       constructor
       . rintro ⟨hzx, hzS⟩
         by_contra hzR
         have : z ∈ S₁.val \ R.val := 𝒥.2 ⟨hzS, hzR⟩
         rw [hx] at this
         exact hzx (𝒳.1 this)
       . intro hzR
         exact ⟨fun h => hxR (h ▸ hzR), hsub hzR⟩
   rw [hup,hdown]
   have hsum : S₁.valᶜ.card + S₁.val.card = n := by
     rw [𝔐,𝒷]
     have hle : S₁.val.card <= n := by simpa [𝒷] using 𝕲 S₁.val
     omega
   exact_mod_cast hsum
 . rw [if_neg hEq,smul_zero]
   by_cases hdiff : (S₁.val \ S₂.val).card = 1
   . obtain ⟨x, hx⟩ := 𝓏.1 hdiff
     have hx1 : x ∈ S₁.val := (𝒥.1 (hx ▸ 𝒭 x)).1
     have hx2 : x ∉ S₂.val := (𝒥.1 (hx ▸ 𝒭 x)).2
     have hdiff2 : (S₂.val \ S₁.val).card = 1 := by
       have h1 : (S₁.val \ S₂.val).card + (S₁.val ∩ S₂.val).card = S₁.val.card := by rw [<- 𝒾 (𝓲 _ _),𝔀]
       have h2 : (S₂.val \ S₁.val).card + (S₂.val ∩ S₁.val).card = S₂.val.card := by rw [<- 𝒾 (𝓲 _ _),𝔀]
       rw [𝕸] at h2
       rw [S₁.property] at h1
       rw [S₂.property] at h2
       omega
     obtain ⟨y, hy⟩ := 𝓏.1 hdiff2
     have hy2 : y ∈ S₂.val := (𝒥.1 (hy ▸ 𝒭 y)).1
     have hy1 : y ∉ S₁.val := (𝒥.1 (hy ▸ 𝒭 y)).2
     have hxy : x ≠ y := fun h => hx2 (h ▸ hy2)
     let T₀ : SubK n (k + 2) := ⟨insert y S₁.val, by simp [hy1,S₁.property]⟩
     let R₀ : SubK n k := ⟨S₁.val.erase x, by rw [𝔁                        hx1,S₁.property]; omega⟩
     have hT₀_eq2 : T₀.val = insert x S₂.val := by
       ext z
       simp only [T₀,𝓁]
       constructor
       . rintro (rfl | hz1)
         . exact Or.inr hy2
         . by_cases hz2 : z ∈ S₂.val
           . exact Or.inr hz2
           . left
             have : z ∈ S₁.val \ S₂.val := 𝒥.2 ⟨hz1, hz2⟩
             rw [hx] at this
             exact 𝒳.1 this
       . rintro (rfl | hz2)
         . exact Or.inr hx1
         . by_cases hz1 : z ∈ S₁.val
           . exact Or.inr hz1
           . left
             have : z ∈ S₂.val \ S₁.val := 𝒥.2 ⟨hz2, hz1⟩
             rw [hy] at this
             exact 𝒳.1 this
     have hR₀_eq2 : R₀.val = S₂.val.erase y := by
       ext z
       simp only [R₀,𝓖]
       constructor
       . rintro ⟨hzx, hz1⟩
         refine ⟨fun h => hy1 (h ▸ hz1), ?_⟩
         by_contra hz2
         have : z ∈ S₁.val \ S₂.val := 𝒥.2 ⟨hz1, hz2⟩
         rw [hx] at this
         exact hzx (𝒳.1 this)
       . rintro ⟨hzy, hz2⟩
         refine ⟨fun h => hx2 (h ▸ hz2), ?_⟩
         by_contra hz1
         have : z ∈ S₂.val \ S₁.val := 𝒥.2 ⟨hz2, hz1⟩
         rw [hy] at this
         exact hzy (𝒳.1 this)
     have hup : (∑ T : SubK n (k + 2), dMat n (k + 1) S₁ T * wMat n (k + 1) T S₂) = (-1 : ℚ) ^ posIn T₀.val y * (-1 : ℚ) ^ posIn T₀.val x := by
       rw [𝒦 T₀]
       . rw [wMat,𝓘]
         have hyT₀ : y ∈ T₀.val := 𝓂 y S₁.val
         have hxT₀ : x ∈ T₀.val := hT₀_eq2 ▸ 𝓂 x S₂.val
         have her1 : T₀.val.erase y = S₁.val := 𝓵 hy1
         have her2 : T₀.val.erase x = S₂.val := by rw [hT₀_eq2,𝓵 hx2]
         rw [dMat_apply_of_erase hyT₀ her1,dMat_apply_of_erase hxT₀ her2]
       . intro T _ hT
         by_cases h1 : S₁.val ⊆ T.val
         . by_cases h2 : S₂.val ⊆ T.val
           . exfalso
             apply hT
             apply Subtype.ext
             have hsub : T₀.val ⊆ T.val := by
               intro z hz
               rcases 𝓁.1 hz with rfl | hz1
               . exact h2 hy2
               . exact h1 hz1
             exact (𝓰 hsub (by rw [T.property,T₀.property])).symm
           . rw [wMat,𝓘,dMat_apply_eq_zero_of_not_subset h2,mul_zero]
         . rw [dMat_apply_eq_zero_of_not_subset h1,zero_mul]
       . intro h; exact absurd (𝒣 T₀) h
     have hdown : (∑ R : SubK n k, wMat n k S₁ R * dMat n k R S₂) = (-1 : ℚ) ^ posIn S₁.val x * (-1 : ℚ) ^ posIn S₂.val y := by
       rw [𝒦 R₀]
       . rw [wMat,𝓘]
         rw [dMat_apply_of_erase hx1 (rfl : S₁.val.erase x = R₀.val), dMat_apply_of_erase hy2 hR₀_eq2.symm]
       . intro R _ hR
         by_cases h1 : R.val ⊆ S₁.val
         . by_cases h2 : R.val ⊆ S₂.val
           . exfalso
             apply hR
             apply Subtype.ext
             have hsub : R.val ⊆ R₀.val := by
               intro z hz
               exact 𝓖.2 ⟨fun h => hx2 (h ▸ h2 hz), h1 hz⟩
             exact 𝓰 hsub (by rw [R.property,R₀.property])
           . rw [dMat_apply_eq_zero_of_not_subset h2,mul_zero]
         . rw [wMat,𝓘,dMat_apply_eq_zero_of_not_subset h1,zero_mul]
       . intro h; exact absurd (𝒣 R₀) h
     rw [hup,hdown]
     have hxT₀ : x ∈ T₀.val := hT₀_eq2 ▸ 𝓂 x S₂.val
     have hyT₀ : y ∈ T₀.val := 𝓂 y S₁.val
     have her1 : T₀.val.erase y = S₁.val := 𝓵 hy1
     have her2 : T₀.val.erase x = S₂.val := by rw [hT₀_eq2,𝓵 hx2]
     rcases lt_or_gt_of_ne hxy with hlt | hgt
     . have p1 : posIn T₀.val y = posIn S₂.val y + 1 := by
         rw [<- her2]; exact posIn_erase_of_lt hxT₀ hlt
       have p2 : posIn S₁.val x = posIn T₀.val x := by rw [<- her1]; exact posIn_erase_of_gt hlt
       rw [p1,<- p2]
       simp [pow_succ]
       ring
     . have p1 : posIn S₂.val y = posIn T₀.val y := by
         rw [<- her2]; exact posIn_erase_of_gt hgt
       have p2 : posIn T₀.val x = posIn S₁.val x + 1 := by rw [<- her1]; exact posIn_erase_of_lt hyT₀ hgt
       rw [<- p1,p2]
       simp [pow_succ]
       ring
   . have hgt1 : 2 <= (S₁.val \ S₂.val).card := by
       have hne0 : (S₁.val \ S₂.val).card ≠ 0 := by
         intro h0
         have hsub : S₁.val ⊆ S₂.val := 𝓚.1 (𝓦.1 h0)
         exact hEq (Subtype.ext (𝓰 hsub (by rw [S₁.property,S₂.property])))
       omega
     have hup0 : (∑ T : SubK n (k + 2), dMat n (k + 1) S₁ T * wMat n (k + 1) T S₂) = 0 := by
       refine 𝒬 fun T _ => ?_
       by_cases h1 : S₁.val ⊆ T.val
       . by_cases h2 : S₂.val ⊆ T.val
         . exfalso
           have hsub : S₁.val \ S₂.val ⊆ T.val \ S₂.val := 𝖑 h1 (le_refl _)
           have hle := 𝔯 hsub
           rw [card_sdiff_sub h2,T.property,S₂.property] at hle
           omega
         . rw [wMat,𝓘,dMat_apply_eq_zero_of_not_subset h2,mul_zero]
       . rw [dMat_apply_eq_zero_of_not_subset h1,zero_mul]
     have hdown0 : (∑ R : SubK n k, wMat n k S₁ R * dMat n k R S₂) = 0 := by
       refine 𝒬 fun R _ => ?_
       by_cases h1 : R.val ⊆ S₁.val
       . by_cases h2 : R.val ⊆ S₂.val
         . exfalso
           have hsub : S₁.val \ S₂.val ⊆ S₁.val \ R.val := 𝖑 (le_refl _) h2
           have hle := 𝔯 hsub
           rw [card_sdiff_sub h1,S₁.property,R.property] at hle
           omega
         . rw [dMat_apply_eq_zero_of_not_subset h2,mul_zero]
       . rw [wMat,𝓘,dMat_apply_eq_zero_of_not_subset h1,zero_mul]
     rw [hup0,hdown0,add_zero]
lemma invCount_insert {n : ℕ} (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n))
   {x : Fin n} (hx : x ∉ V) :
   invCount σ (insert x V) = invCount σ V + (V.filter fun a => a < x /\ σ x < σ a).card + (V.filter fun b => x < b /\ σ b < σ x).card := by
 unfold invCount
 let I := ((insert x V) ×ˢ (insert x V)).filter fun p => p.1 < p.2 /\ σ p.2 < σ p.1
 let I₀ := (V ×ˢ V).filter fun p => p.1 < p.2 /\ σ p.2 < σ p.1
 let A := (V.filter fun a => a < x /\ σ x < σ a).image fun a => (a, x)
 let B := (V.filter fun b => x < b /\ σ b < σ x).image fun b => (x, b)
 have hI : I = I₀ ∪ A ∪ B := by
   ext ⟨a, b⟩
   simp only [I,I₀,A,B,𝓊,𝒝,𝒲, 𝓁,𝒩,Prod.mk.injEq]
   constructor
   . rintro ⟨⟨rfl | ha, rfl | hb⟩, hlt, hσ⟩
     . exact absurd hlt (lt_irrefl _)
     . right; exact ⟨b, ⟨hb, hlt, hσ⟩, rfl, rfl⟩
     . left; right; exact ⟨a, ⟨ha, hlt, hσ⟩, rfl, rfl⟩
     . left; left; exact ⟨⟨ha, hb⟩, hlt, hσ⟩
   . rintro ((⟨⟨ha, hb⟩, hlt, hσ⟩ | ⟨a', ⟨ha', hlt, hσ⟩, rfl, rfl⟩) | ⟨b', ⟨hb', hlt, hσ⟩, rfl, rfl⟩)
     . exact ⟨⟨Or.inr ha, Or.inr hb⟩, hlt, hσ⟩
     . exact ⟨⟨Or.inr ha', Or.inl rfl⟩, hlt, hσ⟩
     . exact ⟨⟨Or.inl rfl, Or.inr hb'⟩, hlt, hσ⟩
 have hD1 : Disjoint I₀ A := by
   rw [𝒯]
   intro p hp1 hp2
   have hpV := (𝒲.1 (𝒝.1 hp1).1).2
   rcases 𝒩.1 hp2 with ⟨a, _, ha⟩
   rw [<- ha] at hpV
   exact hx hpV
 have hD2 : Disjoint (I₀ ∪ A) B := by
   rw [𝒯]
   intro p hp1 hp2
   rcases 𝒩.1 hp2 with ⟨b, _, hb⟩
   rcases 𝓊.1 hp1 with h0 | hA
   . have hpV := (𝒲.1 (𝒝.1 h0).1).1
     rw [<- hb] at hpV
     exact hx hpV
   . rcases 𝒩.1 hA with ⟨a, ha, haeq⟩
     rw [<- haeq] at hb
     exact hx ((Prod.mk.inj hb).1 ▸ (𝒝.1 ha).1)
 have hA : A.card = (V.filter fun a => a < x /\ σ x < σ a).card := 𝒽 _ (fun _ _ h => (Prod.mk.inj h).1)
 have hB : B.card = (V.filter fun b => x < b /\ σ b < σ x).card := 𝒽 _ (fun _ _ h => (Prod.mk.inj h).2)
 change I.card = I₀.card + _ + _
 rw [hI,𝒾 hD2,𝒾 hD1,hA,hB]
lemma invSign_insert_posIn {n : ℕ} (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n))
   {x : Fin n} (hx : x ∉ V) :
   (-1 : ℚ) ^ posIn (V.image σ) (σ x) * invSign σ (insert x V) = invSign σ V * (-1 : ℚ) ^ posIn V x := by
 let c₀ := (V.filter fun z => z < x /\ σ z < σ x).card
 let c₁ := (V.filter fun z => z < x /\ σ x < σ z).card
 let c₂ := (V.filter fun z => x < z /\ σ z < σ x).card
 have hposV : posIn V x = c₀ + c₁ := by
   unfold posIn
   have h := card_filter_add_not (V.filter (· < x)) (fun z => σ z < σ x)
   rw [<- h]
   congr 1
   . congr 1; ext z; simp only [𝒝]; tauto
   . congr 1; ext z
     simp only [𝒝,not_lt]
     constructor
     . rintro ⟨⟨hzV, hzx⟩, hle⟩
       have hne : σ z ≠ σ x := fun heq => ne_of_lt hzx (σ.injective heq)
       exact ⟨hzV, hzx, lt_of_le_of_ne hle hne.symm⟩
     . rintro ⟨hzV, hzx, hlt⟩
       exact ⟨⟨hzV, hzx⟩, le_of_lt hlt⟩
 have hposImg : posIn (V.image σ) (σ x) = c₀ + c₂ := by
   unfold posIn
   have himg : ((V.image σ).filter (· < σ x)).card = (V.filter fun z => σ z < σ x).card := by
     have heq : (V.image σ).filter (· < σ x) = (V.filter fun z => σ z < σ x).image σ := by
       ext y
       simp only [𝒝,𝒩]
       constructor
       . rintro ⟨⟨z, hz, rfl⟩, hlt⟩; exact ⟨z, ⟨hz, hlt⟩, rfl⟩
       . rintro ⟨z, ⟨hz, hlt⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hlt⟩
     rw [heq,𝒽 _ σ.injective]
   rw [himg]
   have h := card_filter_add_not (V.filter fun z => σ z < σ x) (fun z => z < x)
   rw [<- h]
   congr 1
   . congr 1; ext z; simp only [𝒝]; tauto
   . congr 1; ext z
     simp only [𝒝,not_lt]
     constructor
     . rintro ⟨⟨hzV, hσ⟩, hle⟩
       have hne : z ≠ x := fun heq => hx (heq ▸ hzV)
       exact ⟨hzV, lt_of_le_of_ne hle hne.symm, hσ⟩
     . rintro ⟨hzV, hlt, hσ⟩
       exact ⟨⟨hzV, hσ⟩, le_of_lt hlt⟩
 unfold invSign
 rw [<- pow_add,<- pow_add,invCount_insert σ V hx,hposImg,hposV]
 have heq : c₀ + c₂ + (invCount σ V + c₁ + c₂) = invCount σ V + (c₀ + c₁) + 2 * c₂ := by omega
 rw [heq,pow_add,pow_mul]
 norm_num
lemma dMat_mul_Rmat (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
   dMat n k * Rmat n (k + 1) σ = Rmat n k σ * dMat n k := by
 ext S T
 rw [𝒨,𝒨]
 let U₀ : SubK n (k + 1) := ⟨T.val.image σ, by rw [𝒽 _ σ.injective,T.property]⟩
 let V₀ : SubK n k := ⟨S.val.image (σ⁻¹ : Equiv.Perm (Fin n)),
     by rw [𝒽                              _ (σ⁻¹ : Equiv.Perm (Fin n)).injective,S.property]⟩
 have hL : (∑ U : SubK n (k + 1), dMat n k S U * Rmat n (k + 1) σ U T) = dMat n k S U₀ * invSign σ T.val := by
   rw [𝒦 U₀]
   . simp [Rmat,U₀]
   . intro U _ hU
     have hne : U.val ≠ T.val.image σ := fun hv => hU (Subtype.ext hv)
     simp [Rmat,hne]
   . intro h; exact absurd (𝒣 U₀) h
 have hSimg : S.val = V₀.val.image σ := by simp [V₀,𝕉]
 have hR : (∑ V : SubK n k, Rmat n k σ S V * dMat n k V T) = invSign σ V₀.val * dMat n k V₀ T := by
   rw [𝒦 V₀]
   . simp [Rmat,hSimg]
   . intro V _ hV
     have hne : S.val ≠ V.val.image σ := by
       intro hv
       apply hV
       apply Subtype.ext
       rw [hSimg] at hv
       ext x
       constructor <;> intro hx
       . have : σ x ∈ V₀.val.image σ := hv ▸ 𝓇 σ hx
         rcases 𝒩.1 this with ⟨y, hy, hyx⟩
         rwa [<- σ.injective hyx]
       . have : σ x ∈ V.val.image σ := hv.symm ▸ 𝓇 σ hx
         rcases 𝒩.1 this with ⟨y, hy, hyx⟩
         rwa [<- σ.injective hyx]
     simp [Rmat,hne]
   . intro h; exact absurd (𝒣 V₀) h
 rw [hL,hR]
 have hsub_iff : S.val ⊆ U₀.val ↔ V₀.val ⊆ T.val := by
   rw [hSimg]
   constructor <;> intro h x hx
   . have : σ x ∈ T.val.image σ := h (𝓇 σ hx)
     rcases 𝒩.1 this with ⟨y, hy, hyx⟩
     rwa [<- σ.injective hyx]
   . rcases 𝒩.1 hx with ⟨y, hy, rfl⟩
     exact 𝓇 σ (h hy)
 by_cases hsub : V₀.val ⊆ T.val
 . have hd : (T.val \ V₀.val).card = 1 := by
     rw [card_sdiff_sub hsub,T.property,V₀.property]; omega
   obtain ⟨x, hx⟩ := 𝓏.1 hd
   have hxT : x ∈ T.val := (𝒥.1 (hx ▸ 𝒭 x)).1
   have hxV : x ∉ V₀.val := (𝒥.1 (hx ▸ 𝒭 x)).2
   have hTeq : T.val = insert x V₀.val := by
     ext z
     simp only [𝓁]
     constructor
     . intro hzT
       by_cases hzV : z ∈ V₀.val
       . exact Or.inr hzV
       . left
         have : z ∈ T.val \ V₀.val := 𝒥.2 ⟨hzT, hzV⟩
         rw [hx] at this
         exact 𝒳.1 this
     . rintro (rfl | hzV)
       . exact hxT
       . exact hsub hzV
   have hUeq : U₀.val = insert (σ x) S.val := by simp only [U₀,hTeq,Finset.image_insert,hSimg]
   have hσxS : σ x ∉ S.val := by
     rw [hSimg]
     intro hmem
     rcases 𝒩.1 hmem with ⟨y, hy, hyx⟩
     exact hxV (σ.injective hyx ▸ hy)
   have herT : T.val.erase x = V₀.val := by rw [hTeq,𝓵 hxV]
   have herU : U₀.val.erase (σ x) = S.val := by rw [hUeq,𝓵                   hσxS]
   have hσxU : σ x ∈ U₀.val := hUeq ▸ 𝓂                      _ _
   rw [dMat_apply_of_erase hσxU herU,dMat_apply_of_erase hxT herT, hUeq,hTeq,posIn_insert_self,posIn_insert_self,hSimg]
   exact invSign_insert_posIn σ V₀.val hxV
 . rw [dMat_apply_eq_zero_of_not_subset hsub, dMat_apply_eq_zero_of_not_subset (fun h => hsub (hsub_iff.1 h)),zero_mul,mul_zero]
lemma wMat_mul_Rmat (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
   wMat n k * Rmat n k σ = Rmat n (k + 1) σ * wMat n k := by
 have h := congrArg Matrix.transpose (dMat_mul_Rmat n k σ⁻¹)
 simp only [𝔩,Rmat_transpose,inv_inv] at h
 exact h.symm
noncomputable def proj (n k : ℕ) : Matrix (SubK n k) (SubK n k) ℚ := (1 / (n : ℚ)) • (dMat n k * wMat n k)
lemma proj_transpose (n k : ℕ) : (proj n k)ᵀ = proj n k := by
 unfold proj wMat
 rw [Matrix.transpose_smul,𝔩,Matrix.transpose_transpose]
lemma proj_comm_Rmat (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
   proj n k * Rmat n k σ = Rmat n k σ * proj n k := by
 unfold proj
 rw [𝔏,𝔆,𝒱,wMat_mul_Rmat, <- 𝒱,dMat_mul_Rmat,𝒱]
lemma proj_idem {n : ℕ} (hn : 1 <= n) (k : ℕ) :
   proj n k * proj n k = proj n k := by
 have hnQ : (n : ℚ) ≠ 0 := by positivity
 unfold proj
 rw [𝔏,𝔆,smul_smul]
 have hwd : wMat n k * dMat n k = (n : ℚ) • 1 - dMat n (k + 1) * wMat n (k + 1) := eq_sub_of_add_eq' (laplacian_succ n k)
 have hmul : (dMat n k * wMat n k) * (dMat n k * wMat n k) = (n : ℚ) • (dMat n k * wMat n k) := by
   calc (dMat n k * wMat n k) * (dMat n k * wMat n k)
       = dMat n k * (wMat n k * dMat n k) * wMat n k := by simp [𝒱]
     _ = dMat n k * ((n : ℚ) • 1 - dMat n (k + 1) * wMat n (k + 1)) * wMat n k := by rw [hwd]
     _ = (n : ℚ) • (dMat n k * wMat n k) -
         (dMat n k * dMat n (k + 1)) * (wMat n (k + 1) * wMat n k) := by
         simp [Matrix.mul_sub,Matrix.sub_mul,𝔆,𝔏,𝒱]
     _ = (n : ℚ) • (dMat n k * wMat n k) := by rw [dMat_mul_dMat,Matrix.zero_mul,sub_zero]
 rw [hmul,smul_smul]
 congr 1
 field_simp [hnQ]
lemma trace_proj_mul_Rmat {n : ℕ} (hn : 1 <= n) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
   𝓄 (proj n k * Rmat n k σ) = ((P_poly (permPart σ)).coeff k : ℚ) := by
 have hnQ : (n : ℚ) ≠ 0 := by positivity
 induction k with
 | zero =>
   have hp0 : proj n 0 = 1 := by
     unfold proj
     rw [dMat_mul_wMat_zero,smul_smul]
     field_simp [hnQ]
     simp
   rw [hp0,one_mul,tr_Rmat_F,coeff_F_poly_zero hn]
 | succ k ih =>
   have hlap := congrArg (fun M => 𝓄 ((1 / (n : ℚ)) • (M * Rmat n (k + 1) σ)))
     (laplacian_succ n k)
   have h1 : (1 / (n : ℚ)) • (((n : ℚ) • (1 : Matrix (SubK n (k + 1)) (SubK n (k + 1)) ℚ)) * Rmat n (k + 1) σ) = Rmat n (k + 1) σ := by
     rw [𝔏,one_mul,smul_smul]
     field_simp [hnQ]
     simp
   rw [h1,Ĭ,smul_add,Matrix.trace_add] at hlap
   have hleft : (1 / (n : ℚ)) • (dMat n (k + 1) * wMat n (k + 1) * Rmat n (k + 1) σ) = proj n (k + 1) * Rmat n (k + 1) σ := by
     unfold proj
     rw [𝔏]
   have hmid : 𝓄 ((1 / (n : ℚ)) • (wMat n k * dMat n k * Rmat n (k + 1) σ)) = 𝓄 (proj n k * Rmat n k σ) := by
     rw [𝒱,dMat_mul_Rmat,<- 𝒱,𝔦, 𝔤 (wMat n k * Rmat n k σ) (dMat n k),<- 𝒱]
     unfold proj
     rw [𝔏,𝔦]
   rw [hleft,hmid,ih,tr_Rmat_F,coeff_F_poly_succ hn] at hlap
   push_cast at hlap
   linarith
lemma trace_proj {n : ℕ} (hn : 1 <= n) (k : ℕ) :
   𝓄 (proj n k) = (𝒜 (n - 1) k : ℚ) := by
 have h := trace_proj_mul_Rmat hn k 1
 rw [Rmat_one,mul_one,P_poly_one_coeff hn] at h
 exact_mod_cast h
lemma sum_sign_perm {α : Type*} [Fintype α] [DecidableEq α] :
   (∑ π : Equiv.Perm α, ((Equiv.Perm.sign π : ℤ) : ℚ)) =
     if 𝒪 α <= 1 then 1 else 0 := by
 by_cases h : 𝒪 α <= 1
 . rw [if_pos h]
   have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 h
   have huniv : (𝒧 : Finset (Equiv.Perm α)) = {1} := by
     ext π
     simp [Subsingleton.elim π 1]
   rw [huniv,Finset.sum_singleton]
   simp
 . rw [if_neg h]
   have hgt : 1 < 𝒪 α := by omega
   obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 hgt
   let τ := Equiv.swap x y
   have hneg : (∑ π : Equiv.Perm α, ((Equiv.Perm.sign π : ℤ) : ℚ)) = -(∑ π : Equiv.Perm α, ((Equiv.Perm.sign π : ℤ) : ℚ)) := by
     have hbij : (∑ π : Equiv.Perm α, ((Equiv.Perm.sign π : ℤ) : ℚ)) = ∑ π : Equiv.Perm α, ((Equiv.Perm.sign (τ * π) : ℤ) : ℚ) := by
       symm
       exact Ĕ (Equiv.mulLeft τ) _ _ (fun _ => rfl)
     conv_lhs => rw [hbij]
     rw [<- 𝔚]
     refine 𝒠 rfl fun π _ => ?_
     rw [map_mul,Equiv.Perm.sign_swap hxy]
     simp
   linarith
noncomputable def pairSum {n : ℕ} (S T : Finset (Fin n)) : ℚ := ∑ σ : Equiv.Perm (Fin n),
   if S.image σ = S /\ T.image σ = T then invSign σ S * invSign σ T else 0
lemma pairSum_eq {n : ℕ} (S T : Finset (Fin n)) :
   pairSum S T =
     if (S \ T).card <= 1 /\ (T \ S).card <= 1 then
       ((S ∩ T).card.factorial : ℚ) * (((S ∪ T)ᶜ).card.factorial : ℚ)
     else 0 := by
 let A := S ∩ T
 let B := S \ T
 let C := T \ S
 let D := (S ∪ T)ᶜ
 have hAB : Disjoint A B := (𝓲 S T).symm
 have hAC : Disjoint A C := by
   rw [𝒯]
   intro x hxA hxC
   exact (𝒥.1 hxC).2 (𝔈.1 hxA).1
 have hBC : Disjoint B C := by
   rw [𝒯]
   intro x hxB hxC
   exact (𝒥.1 hxB).2 (𝒥.1 hxC).1
 have hAD : Disjoint A D := by
   rw [𝒯]
   intro x hxA hxD
   exact (𝓒.1 hxD) (𝓱 _ (𝔈.1 hxA).1)
 have hBD : Disjoint B D := by
   rw [𝒯]
   intro x hxB hxD
   exact (𝓒.1 hxD) (𝓱 _ (𝒥.1 hxB).1)
 have hCD : Disjoint C D := by
   rw [𝒯]
   intro x hxC hxD
   exact (𝓒.1 hxD) (𝓴 _ (𝒥.1 hxC).1)
 have hSA : A ∪ B = S := by rw [ĝ]; exact 𝔀 S T
 have hTA : A ∪ C = T := by
   ext x; simp only [A,C,𝓊,𝔈,𝒥]
   by_cases hx : x ∈ S <;> tauto
 have hpart : ∀ x : Fin n, x ∈ A \/ x ∈ B \/ x ∈ C \/ x ∈ D := by
   intro x
   by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
   . left; exact 𝔈.2 ⟨hxS, hxT⟩
   . right; left; exact 𝒥.2 ⟨hxS, hxT⟩
   . right; right; left; exact 𝒥.2 ⟨hxT, hxS⟩
   . right; right; right; exact 𝓒.2 (by simp [hxS,hxT])
 have hinv_iff : ∀ σ : Equiv.Perm (Fin n), (S.image σ = S /\ T.image σ = T) ↔
     (A.image σ = A /\ B.image σ = B /\ C.image σ = C /\ D.image σ = D) := by
   intro σ
   constructor
   . rintro ⟨hS, hT⟩
     have mS := mem_iff_of_image_eq σ hS
     have mT := mem_iff_of_image_eq σ hT
     have mkImg : ∀ X : Finset (Fin n), (∀ x, σ x ∈ X ↔ x ∈ X) -> X.image σ = X := by
       intro X hX
       ext y
       simp only [𝒩]
       constructor
       . rintro ⟨x, hx, rfl⟩; exact (hX x).2 hx
       . intro hy
         refine ⟨σ⁻¹ y, ?_, by simp⟩
         exact (hX (σ⁻¹ y)).1 (by simpa using hy)
     refine ⟨mkImg A ?_, mkImg B ?_, mkImg C ?_, mkImg D ?_⟩
     . intro x; simp [A,mS x,mT x]
     . intro x; simp [B,mS x,mT x]
     . intro x; simp [C,mS x,mT x]
     . intro x; simp [D,mS x,mT x]
   . rintro ⟨hA, hB, hC, _⟩
     exact ⟨by rw [<- hSA,𝓽,hA,hB], by rw [<- hTA,𝓽,hA,hC]⟩
 let stabSet : Finset (Equiv.Perm (Fin n)) := 𝒧.filter           fun σ => S.image σ = S /\ T.image σ = T
 have hsum1 : pairSum S T = ∑ σ ∈ stabSet, invSign σ S * invSign σ T := by
   unfold pairSum stabSet
   rw [𝓳]
 rw [hsum1]
 let toTuple : ∀ σ ∈ stabSet, Equiv.Perm A × Equiv.Perm B × Equiv.Perm C × Equiv.Perm D := fun σ hσ =>
   have h4 := (hinv_iff σ).1 (𝒝.1 hσ).2
   (σ.subtypePerm (mem_iff_of_image_eq σ h4.1), σ.subtypePerm (mem_iff_of_image_eq σ h4.2.1), σ.subtypePerm (mem_iff_of_image_eq σ h4.2.2.1), σ.subtypePerm (mem_iff_of_image_eq σ h4.2.2.2))
 have hbij :
     (∑ σ ∈ stabSet, invSign σ S * invSign σ T) = ∑ q : Equiv.Perm A × Equiv.Perm B × Equiv.Perm C × Equiv.Perm D, ((Equiv.Perm.sign q.2.1 : ℤ) : ℚ) * ((Equiv.Perm.sign q.2.2.1 : ℤ) : ℚ) := by
   refine 𝕪 toTuple ?_ ?_ ?_ ?_
   . intro _ _; exact 𝒣 _
   . intro σ₁ hσ₁ σ₂ hσ₂ heq
     have h1 := congrArg Prod.fst heq
     have h2 := congrArg (fun p => p.2.1) heq
     have h3 := congrArg (fun p => p.2.2.1) heq
     have h4 := congrArg (fun p => p.2.2.2) heq
     apply Equiv.Perm.ext
     intro x
     rcases hpart x with hx | hx | hx | hx
     . have := congrArg (fun f => (f ⟨x, hx⟩ : Fin n)) h1
       simpa [toTuple,Equiv.Perm.subtypePerm_apply] using this
     . have := congrArg (fun f => (f ⟨x, hx⟩ : Fin n)) h2
       simpa [toTuple,Equiv.Perm.subtypePerm_apply] using this
     . have := congrArg (fun f => (f ⟨x, hx⟩ : Fin n)) h3
       simpa [toTuple,Equiv.Perm.subtypePerm_apply] using this
     . have := congrArg (fun f => (f ⟨x, hx⟩ : Fin n)) h4
       simpa [toTuple,Equiv.Perm.subtypePerm_apply] using this
   . rintro ⟨pA, pB, pC, pD⟩ _
     let σ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype pA * Equiv.Perm.ofSubtype pB * Equiv.Perm.ofSubtype pC * Equiv.Perm.ofSubtype pD
     have hσA : ∀ (x : Fin n) (hx : x ∈ A), σ x = (pA ⟨x, hx⟩ : Fin n) := by
       intro x hx
       have hB' : x ∉ B := 𝒯.1 hAB hx
       have hC' : x ∉ C := 𝒯.1 hAC hx
       have hD' : x ∉ D := 𝒯.1 hAD hx
       change Equiv.Perm.ofSubtype pA (Equiv.Perm.ofSubtype pB
         (Equiv.Perm.ofSubtype pC (Equiv.Perm.ofSubtype pD x))) = _
       rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hD',Equiv.Perm.ofSubtype_apply_of_not_mem _ hC', Equiv.Perm.ofSubtype_apply_of_not_mem _ hB',Equiv.Perm.ofSubtype_apply_of_mem _ hx]
     have hσB : ∀ (x : Fin n) (hx : x ∈ B), σ x = (pB ⟨x, hx⟩ : Fin n) := by
       intro x hx
       have hC' : x ∉ C := 𝒯.1 hBC hx
       have hD' : x ∉ D := 𝒯.1 hBD hx
       have hyA : (pB ⟨x, hx⟩ : Fin n) ∉ A := 𝓅.1 hAB (pB ⟨x, hx⟩).2
       change Equiv.Perm.ofSubtype pA (Equiv.Perm.ofSubtype pB
         (Equiv.Perm.ofSubtype pC (Equiv.Perm.ofSubtype pD x))) = _
       rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hD',Equiv.Perm.ofSubtype_apply_of_not_mem _ hC', Equiv.Perm.ofSubtype_apply_of_mem _ hx,Equiv.Perm.ofSubtype_apply_of_not_mem _ hyA]
     have hσC : ∀ (x : Fin n) (hx : x ∈ C), σ x = (pC ⟨x, hx⟩ : Fin n) := by
       intro x hx
       have hD' : x ∉ D := 𝒯.1 hCD hx
       have hyA : (pC ⟨x, hx⟩ : Fin n) ∉ A := 𝓅.1 hAC (pC ⟨x, hx⟩).2
       have hyB : (pC ⟨x, hx⟩ : Fin n) ∉ B := 𝓅.1 hBC (pC ⟨x, hx⟩).2
       change Equiv.Perm.ofSubtype pA (Equiv.Perm.ofSubtype pB
         (Equiv.Perm.ofSubtype pC (Equiv.Perm.ofSubtype pD x))) = _
       rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hD',Equiv.Perm.ofSubtype_apply_of_mem _ hx, Equiv.Perm.ofSubtype_apply_of_not_mem _ hyB,Equiv.Perm.ofSubtype_apply_of_not_mem _ hyA]
     have hσD : ∀ (x : Fin n) (hx : x ∈ D), σ x = (pD ⟨x, hx⟩ : Fin n) := by
       intro x hx
       have hyA : (pD ⟨x, hx⟩ : Fin n) ∉ A := 𝓅.1 hAD (pD ⟨x, hx⟩).2
       have hyB : (pD ⟨x, hx⟩ : Fin n) ∉ B := 𝓅.1 hBD (pD ⟨x, hx⟩).2
       have hyC : (pD ⟨x, hx⟩ : Fin n) ∉ C := 𝓅.1 hCD (pD ⟨x, hx⟩).2
       change Equiv.Perm.ofSubtype pA (Equiv.Perm.ofSubtype pB
         (Equiv.Perm.ofSubtype pC (Equiv.Perm.ofSubtype pD x))) = _
       rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx,Equiv.Perm.ofSubtype_apply_of_not_mem _ hyC, Equiv.Perm.ofSubtype_apply_of_not_mem _ hyB,Equiv.Perm.ofSubtype_apply_of_not_mem _ hyA]
     have mkImg : ∀ (X : Finset (Fin n)) (pX : Equiv.Perm X), (∀ (x : Fin n) (hx : x ∈ X), σ x = (pX ⟨x, hx⟩ : Fin n)) -> X.image σ = X := by
       intro X pX hX
       ext y
       simp only [𝒩]
       constructor
       . rintro ⟨x, hx, rfl⟩
         rw [hX x hx]
         exact (pX ⟨x, hx⟩).2
       . intro hy
         refine ⟨(pX⁻¹ ⟨y, hy⟩ : Fin n), (pX⁻¹ ⟨y, hy⟩).2, ?_⟩
         rw [hX _ (pX⁻¹ ⟨y,hy⟩).2]
         simp
     have hAimg := mkImg A pA hσA
     have hBimg := mkImg B pB hσB
     have hCimg := mkImg C pC hσC
     have hDimg := mkImg D pD hσD
     have hσmem : σ ∈ stabSet := 𝒝.2 ⟨𝒣 _, (hinv_iff σ).2 ⟨hAimg, hBimg, hCimg, hDimg⟩⟩
     refine ⟨σ, hσmem, ?_⟩
     refine Prod.ext (Equiv.Perm.ext fun x => Subtype.ext (hσA x.1 x.2))
       (Prod.ext (Equiv.Perm.ext fun x => Subtype.ext (hσB x.1 x.2))
         (Prod.ext (Equiv.Perm.ext fun x => Subtype.ext (hσC x.1 x.2))
           (Equiv.Perm.ext fun x => Subtype.ext (hσD x.1 x.2))))
   . intro σ hσ
     have h4 := (hinv_iff σ).1 (𝒝.1 hσ).2
     rw [<- hSA,<- hTA,invSign_union_disjoint σ hAB h4.1 h4.2.1, invSign_union_disjoint σ hAC h4.1 h4.2.2.1]
     have hsq : invSign σ A * invSign σ B * (invSign σ A * invSign σ C) = invSign σ B * invSign σ C := by
       calc invSign σ A * invSign σ B * (invSign σ A * invSign σ C)
           = (invSign σ A * invSign σ A) * (invSign σ B * invSign σ C) := by ring
         _ = invSign σ B * invSign σ C := by rw [invSign_sq,one_mul]
     rw [hsq,invSign_eq_sub σ h4.2.1,invSign_eq_sub σ h4.2.2.1]
 rw [hbij]
 simp_rw [ā]
 have hfactor :
     (∑ _pA : Equiv.Perm A, ∑ pB : Equiv.Perm B, ∑ pC : Equiv.Perm C, ∑ _pD : Equiv.Perm D, ((Equiv.Perm.sign pB : ℤ) : ℚ) * ((Equiv.Perm.sign pC : ℤ) : ℚ)) =
     (𝒪 (Equiv.Perm A) : ℚ) *
     (∑ pB : Equiv.Perm B, ((Equiv.Perm.sign pB : ℤ) : ℚ)) *
     (∑ pC : Equiv.Perm C, ((Equiv.Perm.sign pC : ℤ) : ℚ)) *
     (𝒪 (Equiv.Perm D) : ℚ) := by
   simp only [𝓃,𝓙,nsmul_eq_mul,<- 𝓍,<- 𝔊]
   ring
 rw [hfactor,sum_sign_perm,sum_sign_perm,𝓧,𝓧, 𝓭,𝓭,𝓭,𝓭]
 by_cases hB : B.card <= 1 <;> by_cases hC : C.card <= 1
 . rw [if_pos hB,if_pos hC,if_pos ⟨hB,hC⟩]; ring
 . rw [if_pos hB,if_neg hC,if_neg (fun h => hC h.2)]; ring
 . rw [if_neg hB,if_pos hC,if_neg (fun h => hB h.1)]; ring
 . rw [if_neg hB,if_neg hC,if_neg (fun h => hB h.1)]; ring
lemma card_SubK (n k : ℕ) : 𝒪 (SubK n k) = 𝒜 n k := by
 have heq : 𝒪 (SubK n k) = ((𝒧 : Finset (Fin n)).powersetCard k).card := by
   rw [<- 𝓭]
   refine 𝒼
     { toFun := fun S => ⟨S.val, 𝔖.2 ⟨𝔴 _, S.property⟩⟩
       invFun := fun S => ⟨S.val, (𝔖.1 S.property).2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }
 rw [heq,𝖚,𝓙,𝒷]
lemma choose_mul_fact_eq {n k : ℕ} (hk : k <= n) :
   (𝒜 n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
 exact_mod_cast 𝓯 hk
lemma sum_pairSum_00 {n j k : ℕ} (hj : j <= n) :
   (∑ S : SubK n j, ∑ T : SubK n k,
     if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 0
     then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
     else 0) =
   if j = k then (n.factorial : ℚ) else 0 := by
 by_cases hjk : j = k
 . subst hjk
   rw [if_pos rfl]
   have hinner : ∀ S : SubK n j, (∑ T : SubK n j,
         if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 0
         then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
         else 0) = (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by
     intro S
     rw [𝒦 S]
     . simp [S.property,𝔐,𝒷]
     . intro T _ hTS
       rw [if_neg]
       rintro ⟨h1, h2⟩
       have hsub1 : S.val ⊆ T.val := 𝓚.1 (𝓦.1 h1)
       have hsub2 : T.val ⊆ S.val := 𝓚.1 (𝓦.1 h2)
       exact hTS (Subtype.ext (𝔱 hsub2 hsub1))
     . intro h; exact absurd (𝒣 S) h
   simp_rw [hinner]
   rw [𝓃,𝓙,card_SubK,nsmul_eq_mul,<- mul_assoc]
   exact choose_mul_fact_eq hj
 . rw [if_neg hjk]
   refine 𝒬 fun S _ => 𝒬 fun T _ => ?_
   rw [if_neg]
   rintro ⟨h1, h2⟩
   have hsub1 : S.val ⊆ T.val := 𝓚.1 (𝓦.1 h1)
   have hsub2 : T.val ⊆ S.val := 𝓚.1 (𝓦.1 h2)
   have heq := 𝔱 hsub1 hsub2
   exact hjk (S.property.symm.trans ((congrArg 𝕏 heq).trans T.property))
lemma sum_pairSum_01 {n j k : ℕ} (hk : k <= n) :
   (∑ S : SubK n j, ∑ T : SubK n k,
     if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 1
     then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
     else 0) =
   if j + 1 = k then (n.factorial : ℚ) else 0 := by
 by_cases hjk : j + 1 = k
 . subst hjk
   rw [if_pos rfl]
   have hinner : ∀ S : SubK n j, (∑ T : SubK n (j + 1),
         if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 1
         then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
         else 0) = ((n - j : ℕ) : ℚ) * (j.factorial : ℚ) * ((n - (j + 1)).factorial : ℚ) := by
     intro S
     have hterm : ∀ T : SubK n (j + 1), (if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 1
          then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
          else 0) =
         if S.val ⊆ T.val then (j.factorial : ℚ) * ((n - (j + 1)).factorial : ℚ) else 0 := by
       intro T
       by_cases hsub : S.val ⊆ T.val
       . have h1 : (S.val \ T.val).card = 0 := 𝓦.2 (𝓚.2 hsub)
         have h2 : (T.val \ S.val).card = 1 := by rw [card_sdiff_sub hsub,T.property,S.property]; omega
         rw [if_pos ⟨h1,h2⟩,if_pos hsub,𝔑.2 hsub, Finset.union_eq_right.2 hsub,S.property,𝔐,T.property,𝒷]
       . have h1 : ¬ (S.val \ T.val).card = 0 := fun h0 =>
           hsub (𝓚.1 (𝓦.1 h0))
         rw [if_neg (fun h => h1 h.1),if_neg hsub]
     simp_rw [hterm]
     rw [<- 𝓳,𝓃,nsmul_eq_mul]
     have hcard : (𝒧.filter fun T : SubK n (j + 1) => S.val ⊆ T.val).card = n - j := by
       have hcomp : S.valᶜ.card = n - j := by rw [𝔐,𝒷,S.property]
       rw [<- hcomp]
       symm
       refine 𝓷
         (fun x (hx : x ∈ S.valᶜ) =>
           (⟨insert x S.val, by
             have hnx : x ∉ S.val := 𝓒.1 hx
             simp [hnx,S.property]⟩ : SubK n (j + 1)))
         ?_ ?_ ?_
       . intro x _; exact 𝒝.2 ⟨𝒣 _, 𝕰 _ _⟩
       . intro x hx y hy hxy
         have hnx : x ∉ S.val := 𝓒.1 hx
         have hval : insert x S.val = insert y S.val := congrArg Subtype.val hxy
         have : x ∈ insert y S.val := hval ▸ 𝓂 x S.val
         rcases 𝓁.1 this with h | h
         . exact h
         . exact absurd h hnx
       . intro T hT
         have hsub : S.val ⊆ T.val := (𝒝.1 hT).2
         have hd : (T.val \ S.val).card = 1 := by rw [card_sdiff_sub hsub,T.property,S.property]; omega
         obtain ⟨x, hx⟩ := 𝓏.1 hd
         have hxT : x ∈ T.val := (𝒥.1                (hx ▸ 𝒭                         x)).1
         have hxS : x ∉ S.val := (𝒥.1 (hx ▸ 𝒭 x)).2
         refine ⟨x, 𝓒.2 hxS, Subtype.ext ?_⟩
         ext z
         simp only [𝓁]
         constructor
         . rintro (rfl | hzS)
           . exact hxT
           . exact hsub hzS
         . intro hzT
           by_cases hzS : z ∈ S.val
           . exact Or.inr hzS
           . left
             have : z ∈ T.val \ S.val := 𝒥.2 ⟨hzT, hzS⟩
             rw [hx] at this
             exact 𝒳.1 this
     rw [hcard]
     ring
   simp_rw [hinner]
   rw [𝓃,𝓙,card_SubK,nsmul_eq_mul]
   have hfact : ((n - j : ℕ) : ℚ) * ((n - (j + 1)).factorial : ℚ) = ((n - j).factorial : ℚ) := by
     have hne : n - j ≠ 0 := by omega
     have hsub : n - (j + 1) = (n - j) - 1 := by omega
     rw [hsub]
     exact_mod_cast 𝕤 hne
   calc (𝒜 n j : ℚ) * (((n - j : ℕ) : ℚ) * (j.factorial : ℚ) * ((n - (j + 1)).factorial : ℚ))
       = (𝒜 n j : ℚ) * (j.factorial : ℚ) * (((n - j : ℕ) : ℚ) * ((n - (j + 1)).factorial : ℚ)) := by ring
     _ = (𝒜          n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by rw [hfact]
     _ = (n.factorial : ℚ) := choose_mul_fact_eq (by omega)
 . rw [if_neg hjk]
   refine 𝒬 fun S _ => 𝒬 fun T _ => ?_
   rw [if_neg]
   rintro ⟨h1, h2⟩
   have hsub : S.val ⊆ T.val := 𝓚.1 (𝓦.1 h1)
   rw [card_sdiff_sub hsub,T.property,S.property] at h2
   have hle : j <= k := by rw [<- S.property,<- T.property]; exact 𝔯 hsub
   omega
lemma sum_pairSum_10 {n j k : ℕ} (hj : j <= n) :
   (∑ S : SubK n j, ∑ T : SubK n k,
     if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 0
     then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
     else 0) =
   if k + 1 = j then (n.factorial : ℚ) else 0 := by
 rw [𝔛]
 have hcongr : ∀ T : SubK n k, ∀ S : SubK n j, (if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 0
      then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
      else 0) =
     (if (T.val \ S.val).card = 0 /\ (S.val \ T.val).card = 1
      then ((T.val ∩ S.val).card.factorial : ℚ) * (((T.val ∪ S.val)ᶜ).card.factorial : ℚ)
      else 0) := by
   intro T S
   by_cases h1 : (S.val \ T.val).card = 1 <;> by_cases h2 : (T.val \ S.val).card = 0
   . rw [if_pos ⟨h1,h2⟩,if_pos ⟨h2,h1⟩,𝕸,ĝ]
   . rw [if_neg (fun h => h2 h.2),if_neg (fun h => h2 h.1)]
   . rw [if_neg (fun h => h1 h.1),if_neg (fun h => h1 h.2)]
   . rw [if_neg (fun h => h1 h.1),if_neg (fun h => h1 h.2)]
 simp_rw [hcongr]
 exact sum_pairSum_01 hj
lemma sum_pairSum_11 {n j k : ℕ} (hk : k <= n) :
   (∑ S : SubK n j, ∑ T : SubK n k,
     if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 1
     then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
     else 0) =
   if j = k /\ 1 <= k /\ k < n then (n.factorial : ℚ) else 0 := by
 by_cases hcond : j = k /\ 1 <= k /\ k < n
 . rcases hcond with ⟨rfl, hk1, hkn⟩
   rw [if_pos ⟨rfl,hk1,hkn⟩]
   have hinner : ∀ S : SubK n j, (∑ T : SubK n j,
         if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 1
         then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
         else 0) =
       (j : ℚ) * ((n - j : ℕ) : ℚ) * ((j - 1).factorial : ℚ) * ((n - (j + 1)).factorial : ℚ) := by
     intro S
     have hterm : ∀ T : SubK n j, (if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 1
          then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
          else 0) =
         if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 1
         then ((j - 1).factorial : ℚ) * ((n - (j + 1)).factorial : ℚ) else 0 := by
       intro T
       split_ifs with h
       . have h1 : (S.val \ T.val).card + (S.val ∩ T.val).card = S.val.card := by
           rw [<- 𝒾 (𝓲 _ _), 𝔀]
         have hinter : (S.val ∩ T.val).card = j - 1 := by rw [h.1,S.property] at h1; omega
         have hunion : (S.val ∪ T.val).card = j + 1 := by
           have hu := 𝕼 S.val T.val
           rw [S.property,T.property,hinter] at hu
           omega
         rw [hinter,𝔐,𝒷,hunion]
       . rfl
     simp_rw [hterm]
     rw [<- 𝓳,𝓃,nsmul_eq_mul]
     have hcard :
         (𝒧.filter fun T : SubK n j =>
           (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 1).card = j * (n - j) := by
       have hprod : (S.val ×ˢ S.valᶜ).card = j * (n - j) := by rw [Finset.card_product,S.property,𝔐,𝒷,S.property]
       rw [<- hprod]
       symm
       refine 𝓷
         (fun p (hp : p ∈ S.val ×ˢ S.valᶜ) =>
           (⟨insert p.2 (S.val.erase p.1), by
             rcases 𝒲.1 hp with ⟨hp1, hp2⟩
             have hnp2 : p.2 ∉ S.val.erase p.1 := fun h => 𝓒.1 hp2 (𝖜 h)
             rw [𝔝 hnp2,𝔁 hp1,S.property]
             omega⟩ : SubK n j))
         ?_ ?_ ?_
       . intro p hp
         rcases 𝒲.1 hp with ⟨hp1, hp2⟩
         have hp2' : p.2 ∉ S.val := 𝓒.1 hp2
         have hpne : p.1 ≠ p.2 := fun h => hp2' (h ▸ hp1)
         refine 𝒝.2 ⟨𝒣 _, ?_, ?_⟩
         . have hs1 : S.val \ insert p.2 (S.val.erase p.1) = {p.1} := by
             ext z
             simp only [𝒥,𝓁,𝓖,𝒳]
             constructor
             . rintro ⟨hzS, hnot⟩
               by_contra hzp
               exact hnot (Or.inr ⟨hzp, hzS⟩)
             . rintro rfl
               exact ⟨hp1, by simp [hpne]⟩
           rw [hs1,𝓼]
         . have hs2 : insert p.2 (S.val.erase p.1) \ S.val = {p.2} := by
             ext z
             simp only [𝒥,𝓁,𝓖,𝒳]
             constructor
             . rintro ⟨rfl | ⟨_, hzS⟩, hnot⟩
               . rfl
               . exact absurd hzS hnot
             . rintro rfl
               exact ⟨Or.inl rfl, hp2'⟩
           rw [hs2,𝓼]
       . intro p hp q hq heq
         rcases 𝒲.1 hp with ⟨hp1, hp2⟩
         rcases 𝒲.1 hq with ⟨hq1, hq2⟩
         have hp2' : p.2 ∉ S.val := 𝓒.1 hp2
         have hq2' : q.2 ∉ S.val := 𝓒.1 hq2
         have hval : insert p.2 (S.val.erase p.1) = insert q.2 (S.val.erase q.1) :=
           congrArg Subtype.val heq
         have e2 : p.2 = q.2 := by
           have : p.2 ∈ insert q.2 (S.val.erase q.1) := hval ▸ 𝓂 _ _
           rcases 𝓁.1 this with h | h
           . exact h
           . exact absurd (𝖜 h) hp2'
         have e1 : p.1 = q.1 := by
           by_contra hne
           have : p.1 ∈ insert q.2 (S.val.erase q.1) := 𝓜 (𝓖.2 ⟨hne, hp1⟩)
           rw [<- hval] at this
           rcases 𝓁.1 this with h | h
           . exact hp2' (h ▸ hp1)
           . simp at h
         exact Prod.ext e1 e2
       . intro T hT
         rcases (𝒝.1 hT).2 with ⟨h1, h2⟩
         obtain ⟨x, hx⟩ := 𝓏.1 h1
         obtain ⟨y, hy⟩ := 𝓏.1 h2
         have hxS : x ∈ S.val := (𝒥.1 (hx ▸ 𝒭 x)).1
         have hxT : x ∉ T.val := (𝒥.1 (hx ▸ 𝒭 x)).2
         have hyT : y ∈ T.val := (𝒥.1 (hy ▸ 𝒭 y)).1
         have hyS : y ∉ S.val := (𝒥.1 (hy ▸ 𝒭 y)).2
         refine ⟨(x, y), 𝒲.2 ⟨hxS, 𝓒.2 hyS⟩, Subtype.ext ?_⟩
         ext z
         simp only [𝓁,𝓖]
         constructor
         . rintro (rfl | ⟨hzx, hzS⟩)
           . exact hyT
           . by_contra hzT
             have : z ∈ S.val \ T.val := 𝒥.2 ⟨hzS, hzT⟩
             rw [hx] at this
             exact hzx (𝒳.1 this)
         . intro hzT
           by_cases hzS : z ∈ S.val
           . right; exact ⟨fun h => hxT (h ▸ hzT), hzS⟩
           . left
             have : z ∈ T.val \ S.val := 𝒥.2 ⟨hzT, hzS⟩
             rw [hy] at this
             exact 𝒳.1 this
     rw [hcard]
     push_cast
     ring
   simp_rw [hinner]
   rw [𝓃,𝓙,card_SubK,nsmul_eq_mul]
   have hf1 : (j : ℚ) * ((j - 1).factorial : ℚ) = (j.factorial : ℚ) := by exact_mod_cast 𝕤 (by omega)
   have hf2 : ((n - j : ℕ) : ℚ) * ((n - (j + 1)).factorial : ℚ) = ((n - j).factorial : ℚ) := by
     have hsub : n - (j + 1) = (n - j) - 1 := by omega
     rw [hsub]
     exact_mod_cast 𝕤 (by omega)
   calc (𝒜 n j : ℚ) * ((j : ℚ) * ((n - j : ℕ) : ℚ) * ((j - 1).factorial : ℚ) * ((n - (j + 1)).factorial : ℚ))
       = (𝒜 n j : ℚ) * ((j : ℚ) * ((j - 1).factorial : ℚ)) * (((n - j : ℕ) : ℚ) * ((n - (j + 1)).factorial : ℚ)) := by ring
     _ = (𝒜          n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by rw [hf1,hf2]
     _ = (n.factorial : ℚ) := choose_mul_fact_eq hk
 . rw [if_neg hcond]
   refine 𝒬 fun S _ => 𝒬 fun T _ => ?_
   rw [if_neg]
   rintro ⟨h1, h2⟩
   have ha : (S.val \ T.val).card + (S.val ∩ T.val).card = S.val.card := by rw [<- 𝒾 (𝓲 _ _),𝔀]
   have hb : (T.val \ S.val).card + (T.val ∩ S.val).card = T.val.card := by rw [<- 𝒾 (𝓲 _ _),𝔀]
   rw [𝕸] at hb
   rw [h1,S.property] at ha
   rw [h2,T.property] at hb
   have hu := 𝕼 S.val T.val
   have hule : (S.val ∪ T.val).card <= n := by simpa [𝒷] using 𝕲 (S.val ∪ T.val)
   rw [S.property,T.property] at hu
   apply hcond
   refine ⟨by omega, by omega, by omega⟩
noncomputable def fInner (n j k : ℕ) : ℚ := ∑ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff j : ℚ) * ((F_poly (permPart σ)).coeff k : ℚ)
lemma fInner_eq {n j k : ℕ} (hj : j <= n) (hk : k <= n) :
   fInner n j k = (if j = k then (n.factorial : ℚ) else 0) + (if j + 1 = k then (n.factorial : ℚ) else 0) + (if k + 1 = j then (n.factorial : ℚ) else 0) + (if j = k /\ 1 <= k /\ k < n then (n.factorial : ℚ) else 0) := by
 unfold fInner
 have h1 : ∀ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff j : ℚ) * ((F_poly (permPart σ)).coeff k : ℚ) = ∑ S : SubK n j, ∑ T : SubK n k,
       if S.val.image σ = S.val /\ T.val.image σ = T.val
       then invSign σ S.val * invSign σ T.val else 0 := by
   intro σ
   rw [<- tr_Rmat_F j σ,<- tr_Rmat_F k σ]
   unfold 𝓄 𝖀 Rmat
   simp only [𝒤]
   rw [𝔊]
   refine 𝒠 rfl fun S _ => ?_
   rw [𝓍]
   refine 𝒠 rfl fun T _ => ?_
   by_cases hS : S.val.image σ = S.val <;> by_cases hT : T.val.image σ = T.val
   . rw [if_pos hS.symm,if_pos hT.symm,if_pos ⟨hS,hT⟩]
   . have hT' : T.val ≠ T.val.image σ := fun h => hT h.symm
     rw [if_pos hS.symm,if_neg hT',mul_zero,if_neg (fun h => hT h.2)]
   . have hS' : S.val ≠ S.val.image σ := fun h => hS h.symm
     rw [if_neg hS',zero_mul,if_neg (fun h => hS h.1)]
   . have hS' : S.val ≠ S.val.image σ := fun h => hS h.symm
     rw [if_neg hS',zero_mul,if_neg (fun h => hS h.1)]
 simp_rw [h1]
 rw [𝔛]
 have hswap :
     (∑ S : SubK n j, ∑ σ : Equiv.Perm (Fin n), ∑ T : SubK n k,
       if S.val.image σ = S.val /\ T.val.image σ = T.val
       then invSign σ S.val * invSign σ T.val else 0) =
     ∑ S : SubK n j, ∑ T : SubK n k, pairSum S.val T.val := by
   refine 𝒠 rfl fun S _ => ?_
   rw [𝔛]
   rfl
 rw [hswap]
 simp_rw [pairSum_eq]
 have hsplit : ∀ S : SubK n j, ∀ T : SubK n k, (if (S.val \ T.val).card <= 1 /\ (T.val \ S.val).card <= 1
      then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
      else 0) =
     (if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 0
      then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
      else 0) +
     (if (S.val \ T.val).card = 0 /\ (T.val \ S.val).card = 1
      then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
      else 0) +
     (if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 0
      then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
      else 0) +
     (if (S.val \ T.val).card = 1 /\ (T.val \ S.val).card = 1
      then ((S.val ∩ T.val).card.factorial : ℚ) * (((S.val ∪ T.val)ᶜ).card.factorial : ℚ)
      else 0) := by
   intro S T
   generalize (S.val \ T.val).card = a
   generalize (T.val \ S.val).card = b
   rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp
 simp_rw [hsplit,𝓐]
 rw [sum_pairSum_00 hj,sum_pairSum_01 hk,sum_pairSum_10 hj,sum_pairSum_11 hk]
lemma sum_F_mul_P_eq_zero {n : ℕ} (hn : 1 <= n) :
   ∀ k j, k + 2 <= j -> j <= n →
     (∑ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff j : ℚ) * ((P_poly (permPart σ)).coeff k : ℚ)) = 0 := by
 intro k
 induction k with
 | zero =>
   intro j hj1 hj2
   have hcongr : ∀ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff j : ℚ) * ((P_poly (permPart σ)).coeff 0 : ℚ) = ((F_poly (permPart σ)).coeff j : ℚ) * ((F_poly (permPart σ)).coeff 0 : ℚ) := by
     intro σ; rw [coeff_F_poly_zero hn]
   simp_rw [hcongr]
   change fInner n j 0 = 0
   rw [fInner_eq hj2 (𝖊 n),if_neg (by omega),if_neg (by omega), if_neg (by omega),if_neg (by omega)]
   ring
 | succ k ih =>
   intro j hj1 hj2
   have hcongr : ∀ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff j : ℚ) * ((P_poly (permPart σ)).coeff (k + 1) : ℚ) = ((F_poly (permPart σ)).coeff j : ℚ) * ((F_poly (permPart σ)).coeff (k + 1) : ℚ) -
       ((F_poly (permPart σ)).coeff j : ℚ) * ((P_poly (permPart σ)).coeff k : ℚ) := by
     intro σ
     have h := coeff_F_poly_succ hn (permPart σ) k
     have hQ : ((F_poly (permPart σ)).coeff (k + 1) : ℚ) = ((P_poly (permPart σ)).coeff k : ℚ) + ((P_poly (permPart σ)).coeff (k + 1) : ℚ) := by
       exact_mod_cast h
     rw [hQ]
     ring
   simp_rw [hcongr,𝒹]
   have hA : (∑ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff j : ℚ) * ((F_poly (permPart σ)).coeff (k + 1) : ℚ)) = 0 := by
     change fInner n j (k + 1) = 0
     rw [fInner_eq hj2 (by omega),if_neg (by omega),if_neg (by omega), if_neg (by omega),if_neg (by omega)]
     ring
   rw [hA,ih j (by omega) hj2,sub_zero]
lemma sum_F_succ_mul_P {n : ℕ} (hn : 1 <= n) (k : ℕ) (hk : k + 1 <= n) :
   (∑ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff (k + 1) : ℚ) * ((P_poly (permPart σ)).coeff k : ℚ)) = (n.factorial : ℚ) := by
 cases k with
 | zero =>
   have hcongr : ∀ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff 1 : ℚ) * ((P_poly (permPart σ)).coeff 0 : ℚ) = ((F_poly (permPart σ)).coeff 1 : ℚ) * ((F_poly (permPart σ)).coeff 0 : ℚ) := by
     intro σ; rw [coeff_F_poly_zero hn]
   simp_rw [hcongr]
   change fInner n 1 0 = (n.factorial : ℚ)
   rw [fInner_eq hk (𝖊 n),if_neg (by omega),if_neg (by omega), if_pos rfl,if_neg (by omega)]
   ring
 | succ k =>
   have hcongr : ∀ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff (k + 2) : ℚ) * ((P_poly (permPart σ)).coeff (k + 1) : ℚ) = ((F_poly (permPart σ)).coeff (k + 2) : ℚ) * ((F_poly (permPart σ)).coeff (k + 1) : ℚ) -
       ((F_poly (permPart σ)).coeff (k + 2) : ℚ) * ((P_poly (permPart σ)).coeff k : ℚ) := by
     intro σ
     have h := coeff_F_poly_succ hn (permPart σ) k
     have hQ : ((F_poly (permPart σ)).coeff (k + 1) : ℚ) = ((P_poly (permPart σ)).coeff k : ℚ) + ((P_poly (permPart σ)).coeff (k + 1) : ℚ) := by
       exact_mod_cast h
     rw [hQ]
     ring
   simp_rw [hcongr,𝒹]
   have hA : (∑ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff (k + 2) : ℚ) * ((F_poly (permPart σ)).coeff (k + 1) : ℚ)) = (n.factorial : ℚ) := by
     change fInner n (k + 2) (k + 1) = (n.factorial : ℚ)
     rw [fInner_eq hk (by omega),if_neg (by omega),if_neg (by omega), if_pos rfl,if_neg (by omega)]
     ring
   rw [hA,sum_F_mul_P_eq_zero hn k (k + 2) (le_refl _) hk,sub_zero]
lemma hook_char_norm_sq {n : ℕ} (hn : 1 <= n) (k : ℕ) (hk : k < n) :
   (∑ σ : Equiv.Perm (Fin n), ((P_poly (permPart σ)).coeff k : ℚ) ^ 2) = (n.factorial : ℚ) := by
 induction k with
 | zero =>
   have hcongr : ∀ σ : Equiv.Perm (Fin n), ((P_poly (permPart σ)).coeff 0 : ℚ) ^ 2 = ((F_poly (permPart σ)).coeff 0 : ℚ) * ((F_poly (permPart σ)).coeff 0 : ℚ) := by
     intro σ; rw [coeff_F_poly_zero hn,sq]
   simp_rw [hcongr]
   change fInner n 0 0 = (n.factorial : ℚ)
   rw [fInner_eq (𝖊 n) (𝖊 n),if_pos rfl,if_neg (by omega), if_neg (by omega)]
   ring
 | succ k ih =>
   have hcongr : ∀ σ : Equiv.Perm (Fin n), ((P_poly (permPart σ)).coeff (k + 1) : ℚ) ^ 2 = ((F_poly (permPart σ)).coeff (k + 1) : ℚ) * ((F_poly (permPart σ)).coeff (k + 1) : ℚ) -
       2 * (((F_poly (permPart σ)).coeff (k + 1) : ℚ) * ((P_poly (permPart σ)).coeff k : ℚ)) +
       ((P_poly (permPart σ)).coeff k : ℚ) ^ 2 := by
     intro σ
     have h := coeff_F_poly_succ hn (permPart σ) k
     have hQ : ((F_poly (permPart σ)).coeff (k + 1) : ℚ) = ((P_poly (permPart σ)).coeff k : ℚ) + ((P_poly (permPart σ)).coeff (k + 1) : ℚ) := by
       exact_mod_cast h
     rw [hQ]
     ring
   simp_rw [hcongr,𝓐,𝒹,<- 𝓍]
   have hA : (∑ σ : Equiv.Perm (Fin n), ((F_poly (permPart σ)).coeff (k + 1) : ℚ) * ((F_poly (permPart σ)).coeff (k + 1) : ℚ)) = 2 * (n.factorial : ℚ) := by
     change fInner n (k + 1) (k + 1) = 2 * (n.factorial : ℚ)
     rw [fInner_eq (by omega) (by omega),if_pos rfl,if_neg (by omega), if_pos ⟨rfl,by omega,hk⟩]
     ring
   rw [hA,sum_F_succ_mul_P hn k (by omega),ih (by omega)]
   ring
def matEquivFun (α : Type*) : Matrix α α ℚ ≃ₗ[ℚ] (α × α -> ℚ) where
 toFun A p := A p.1 p.2
 invFun f := 𝒿 fun i j => f (i, j)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
 left_inv _ := rfl
 right_inv _ := rfl
noncomputable def matBasis (α : Type*) [Fintype α] [DecidableEq α] :
   Module.Basis (α × α) ℚ (Matrix α α ℚ) :=
 (Pi.basisFun ℚ (α × α)).map (matEquivFun α).symm
lemma matBasis_apply {α : Type*} [Fintype α] [DecidableEq α] (p : α × α) (r s : α) :
   matBasis α p r s = if (r, s) = p then 1 else 0 := by
 simp only [matBasis,Module.Basis.map_apply,Pi.basisFun_apply]
 change Pi.single (M := fun _ => ℚ) p (1 : ℚ) (r, s) = _
 by_cases h : (r, s) = p <;> simp [h]
lemma matBasis_repr {α : Type*} [Fintype α] [DecidableEq α]
   (A : Matrix α α ℚ) (p : α × α) :
   (matBasis α).repr A p = A p.1 p.2 := by
 simp only [matBasis,Module.Basis.map_repr,LinearEquiv.symm_symm]
 rfl
lemma mul_mb_diag {α : Type*} [Fintype α] [DecidableEq α]
   (X Y : Matrix α α ℚ) (p : α × α) :
   (X * matBasis α p * Y) p.1 p.2 = X p.1 p.1 * Y p.2 p.2 := by
 rw [𝒨]
 have hrow : ∀ r : α, (X * matBasis α p) p.1 r = if r = p.2 then X p.1 p.1 else 0 := by
   intro r
   rw [𝒨]
   simp_rw [matBasis_apply]
   rw [𝒦 p.1]
   . by_cases hr : r = p.2
     . simp [hr]
     . have hpne : (p.1, r) ≠ p := fun h => hr (congrArg Prod.snd h)
       simp [hr,hpne]
   . intro s _ hs
     have hne : (s, r) ≠ p := fun h => hs (congrArg Prod.fst h)
     simp [hne]
   . intro h; exact absurd (𝒣 p.1) h
 simp_rw [hrow]
 rw [𝒦 p.2]
 . simp
 . intro r _ hr; simp [hr]
 . intro h; exact absurd (𝒣 p.2) h
lemma fr_rng_tr {V ι : Type*} [AddCommGroup V] [Module ℚ V]
   [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ V) (f : V →ₗ[ℚ] V)
   (hf : ∀ v, f (f v) = f v) :
   (Module.finrank ℚ (LinearMap.range f) : ℚ) = 𝓄 (LinearMap.toMatrix b b f) := by
 have : FiniteDimensional ℚ V := Module.Finite.of_basis b
 let e : (LinearMap.range f × LinearMap.ker f) ≃ₗ[ℚ] V :=
   { toFun := fun p => p.1.val + p.2.val
     invFun := fun v => (⟨f v, ⟨v, rfl⟩⟩, ⟨v - f v, by simp [LinearMap.mem_ker,hf]⟩)
     map_add' := fun p q => by simp; abel
     map_smul' := fun c p => by simp [smul_add]
     left_inv := fun p => by
       rcases p with ⟨⟨x, y, rfl⟩, ⟨z, hz⟩⟩
       rw [LinearMap.mem_ker] at hz
       apply Prod.ext <;> apply Subtype.ext <;> simp [hf,hz]
     right_inv := fun v => by simp }
 let bR := Module.finBasis ℚ (LinearMap.range f)
 let bK := Module.finBasis ℚ (LinearMap.ker f)
 let b' := (bR.prod bK).map e
 let P := LinearMap.toMatrix b b' (LinearMap.id : V →ₗ[ℚ] V)
 let Q := LinearMap.toMatrix b' b (LinearMap.id : V →ₗ[ℚ] V)
 let M := LinearMap.toMatrix b b f
 let M' := LinearMap.toMatrix b' b' f
 have hM' : M' = P * M * Q := by
   dsimp only [M',P,M,Q]
   rw [<- LinearMap.toMatrix_comp b b b' LinearMap.id f, <- LinearMap.toMatrix_comp b' b b' (LinearMap.id.comp f) LinearMap.id]
   rfl
 have hQP : Q * P = 1 := by
   dsimp only [Q,P]
   rw [<- LinearMap.toMatrix_comp b b' b LinearMap.id LinearMap.id,LinearMap.id_comp, LinearMap.toMatrix_id]
 have htr : 𝓄 M' = 𝓄 M := by rw [hM',𝔤 (P * M) Q,<- 𝒱,hQP,one_mul]
 rw [<- htr]
 unfold 𝓄 𝖀
 rw [𝕦]
 have hL : ∀ i : Fin (Module.finrank ℚ (LinearMap.range f)), M' (Sum.inl i) (Sum.inl i) = 1 := by
   intro i
   dsimp only [M']
   rw [LinearMap.toMatrix_apply]
   have hmem : b' (Sum.inl i) ∈ LinearMap.range f := by
     simp only [b',Module.Basis.map_apply,Module.Basis.prod_apply,Sum.elim_inl, 𝔔,LinearMap.inl_apply,e,LinearEquiv.coe_mk,LinearMap.coe_mk, AddHom.coe_mk,ZeroMemClass.coe_zero,add_zero]
     exact (bR i).2
   rcases hmem with ⟨y, hy⟩
   have hfix : f (b' (Sum.inl i)) = b' (Sum.inl i) := by rw [<- hy,hf]
   rw [hfix,Module.Basis.repr_self,Finsupp.single_eq_same]
 have hR : ∀ j : Fin (Module.finrank ℚ (LinearMap.ker f)), M' (Sum.inr j) (Sum.inr j) = 0 := by
   intro j
   dsimp only [M']
   rw [LinearMap.toMatrix_apply]
   have hker : b' (Sum.inr j) ∈ LinearMap.ker f := by
     simp only [b',Module.Basis.map_apply,Module.Basis.prod_apply,Sum.elim_inr, 𝔔,LinearMap.inr_apply,e,LinearEquiv.coe_mk,LinearMap.coe_mk, AddHom.coe_mk,ZeroMemClass.coe_zero,zero_add]
     exact (bK j).2
   rw [LinearMap.mem_ker.1 hker,map_zero]
   rfl
 simp_rw [hL,hR]
 simp
noncomputable def P_op (n k : ℕ) :
   Matrix (SubK n k) (SubK n k) ℚ →ₗ[ℚ] Matrix (SubK n k) (SubK n k) ℚ where
 toFun A := (1 / (n.factorial : ℚ)) •
   ∑ g : Equiv.Perm (Fin n), (proj n k * Rmat n k g) * A * (Rmat n k g⁻¹ * proj n k)
 map_add' A B := by simp [Matrix.mul_add,Ĭ,𝓐,smul_add]
 map_smul' c A := by
   dsimp only [RingHom.id_apply]
   simp_rw [𝔆,𝔏,<- 𝖆]
   rw [smul_comm]
lemma P_op_idem {n : ℕ} (hn : 1 <= n) (k : ℕ)
   (A : Matrix (SubK n k) (SubK n k) ℚ) :
   P_op n k (P_op n k A) = P_op n k A := by
 have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓫 n
 dsimp only [P_op,LinearMap.coe_mk,AddHom.coe_mk]
 simp_rw [𝔆,𝔏,<- 𝖆,smul_smul]
 have hinner : ∀ g : Equiv.Perm (Fin n), (proj n k * Rmat n k g) * (∑ h : Equiv.Perm (Fin n), (proj n k * Rmat n k h) * A * (Rmat n k h⁻¹ * proj n k)) * (Rmat n k g⁻¹ * proj n k) = ∑ u : Equiv.Perm (Fin n), (proj n k * Rmat n k u) * A * (Rmat n k u⁻¹ * proj n k) := by
   intro g
   rw [𝓍,𝔊]
   refine Ĕ (Equiv.mulLeft g) _ _ fun h => ?_
   have hL : (proj n k * Rmat n k g) * (proj n k * Rmat n k h) = proj n k * Rmat n k (g * h) := by
     calc (proj n k * Rmat n k g) * (proj n k * Rmat n k h)
         = proj n k * (Rmat n k g * proj n k) * Rmat n k h := by simp [𝒱]
       _ = proj n k * (proj n k * Rmat n k g) * Rmat n k h := by rw [proj_comm_Rmat]
       _ = (proj n k * proj n k) * (Rmat n k g * Rmat n k h) := by simp [𝒱]
       _ = proj n k * Rmat n k (g * h) := by rw [proj_idem hn,Rmat_mul]
   have hR : (Rmat n k h⁻¹ * proj n k) * (Rmat n k g⁻¹ * proj n k) = Rmat n k (g * h)⁻¹ * proj n k := by
     calc (Rmat n k h⁻¹ * proj n k) * (Rmat n k g⁻¹ * proj n k)
         = Rmat n k h⁻¹ * (proj n k * Rmat n k g⁻¹) * proj n k := by simp [𝒱]
       _ = Rmat n k h⁻¹ * (Rmat n k g⁻¹ * proj n k) * proj n k := by rw [proj_comm_Rmat]
       _ = (Rmat n k h⁻¹ * Rmat n k g⁻¹) * (proj n k * proj n k) := by simp [𝒱]
       _ = Rmat n k (g * h)⁻¹ * proj n k := by rw [proj_idem hn,<- Rmat_mul,mul_inv_rev]
   calc (proj n k * Rmat n k g) * ((proj n k * Rmat n k h) * A * (Rmat n k h⁻¹ * proj n k)) * (Rmat n k g⁻¹ * proj n k)
       = ((proj n k * Rmat n k g) * (proj n k * Rmat n k h)) * A * ((Rmat n k h⁻¹ * proj n k) * (Rmat n k g⁻¹ * proj n k)) := by simp [𝒱]
     _ = (proj n k * Rmat n k (g * h)) * A * (Rmat n k (g * h)⁻¹ * proj n k) := by rw [hL,hR]
 simp_rw [hinner]
 rw [𝓃,𝓙,𝓧,𝒷, <- 𝕥 ℚ,smul_smul]
 congr 1
 field_simp [hnf]
lemma trace_Rmat_inv_mul_proj {n : ℕ} (hn : 1 <= n) (k : ℕ) (g : Equiv.Perm (Fin n)) :
   𝓄 (Rmat n k g⁻¹ * proj n k) = ((P_poly (permPart g)).coeff k : ℚ) := by
 rw [<- 𝖟,𝔩,proj_transpose,Rmat_transpose,inv_inv, trace_proj_mul_Rmat hn]
lemma trace_toMatrix_P_op {n : ℕ} (hn : 1 <= n) (k : ℕ) (hk : k < n) :
   𝓄 (LinearMap.toMatrix (matBasis (SubK n k)) (matBasis (SubK n k)) (P_op n k)) = 1 := by
 have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓫 n
 unfold 𝓄 𝖀
 have hdiag : ∀ p : SubK n k × SubK n k, LinearMap.toMatrix (matBasis (SubK n k)) (matBasis (SubK n k)) (P_op n k) p p = (1 / (n.factorial : ℚ)) * ∑ g : Equiv.Perm (Fin n), (proj n k * Rmat n k g) p.1 p.1 * (Rmat n k g⁻¹ * proj n k) p.2 p.2 := by
   intro p
   rw [LinearMap.toMatrix_apply,matBasis_repr]
   dsimp only [P_op,LinearMap.coe_mk,AddHom.coe_mk]
   rw [𝕑,smul_eq_mul,Matrix.sum_apply]
   congr 1
   refine 𝒠 rfl fun g _ => ?_
   exact mul_mb_diag (proj n k * Rmat n k g) (Rmat n k g⁻¹ * proj n k) p
 simp_rw [hdiag]
 rw [<- 𝓍,𝔛]
 have hinner : ∀ g : Equiv.Perm (Fin n), (∑ p : SubK n k × SubK n k, (proj n k * Rmat n k g) p.1 p.1 * (Rmat n k g⁻¹ * proj n k) p.2 p.2) = ((P_poly (permPart g)).coeff k : ℚ) ^ 2 := by
   intro g
   rw [ā]
   simp_rw [<- 𝓍,<- 𝔊]
   change 𝓄 (proj n k * Rmat n k g) * 𝓄 (Rmat n k g⁻¹ * proj n k) = _
   rw [trace_proj_mul_Rmat hn,trace_Rmat_inv_mul_proj hn,sq]
 simp_rw [hinner]
 rw [hook_char_norm_sq hn k hk]
 field_simp [hnf]
lemma P_op_proj {n : ℕ} (hn : 1 <= n) (k : ℕ) :
   P_op n k (proj n k) = proj n k := by
 have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓫 n
 dsimp only [P_op,LinearMap.coe_mk,AddHom.coe_mk]
 have hterm : ∀ g : Equiv.Perm (Fin n), (proj n k * Rmat n k g) * proj n k * (Rmat n k g⁻¹ * proj n k) = proj n k := by
   intro g
   calc (proj n k * Rmat n k g) * proj n k * (Rmat n k g⁻¹ * proj n k)
       = proj n k * (Rmat n k g * proj n k) * (Rmat n k g⁻¹ * proj n k) := by simp [𝒱]
     _ = proj n k * (proj n k * Rmat n k g) * (Rmat n k g⁻¹ * proj n k) := by rw [proj_comm_Rmat]
     _ = (proj n k * proj n k) * (Rmat n k g * Rmat n k g⁻¹) * proj n k := by simp [𝒱]
     _ = proj n k := by rw [proj_idem hn,<- Rmat_mul,mul_inv_cancel,Rmat_one,mul_one,proj_idem hn]
 simp_rw [hterm]
 rw [𝓃,𝓙,𝓧,𝒷, <- 𝕥 ℚ,smul_smul]
 have h1 : (1 / (n.factorial : ℚ)) * (n.factorial : ℚ) = 1 := by field_simp [hnf]
 rw [h1,one_smul]
lemma rng_Pop {n : ℕ} (hn : 1 <= n) (k : ℕ) (hk : k < n)
   {A : Matrix (SubK n k) (SubK n k) ℚ} (hA : A ∈ LinearMap.range (P_op n k)) :
   ∃ c : ℚ, A = c • proj n k := by
 have hfr : Module.finrank ℚ (LinearMap.range (P_op n k)) = 1 := by
   have h := fr_rng_tr (matBasis (SubK n k)) (P_op n k) (P_op_idem hn k)
   rw [trace_toMatrix_P_op hn k hk] at h
   exact_mod_cast h
 have : FiniteDimensional ℚ (Matrix (SubK n k) (SubK n k) ℚ) := Module.Finite.of_basis (matBasis (SubK n k))
 let bR := Module.finBasis ℚ (LinearMap.range (P_op n k))
 let i₀ : Fin (Module.finrank ℚ (LinearMap.range (P_op n k))) := ⟨0, by omega⟩
 have huniq : ∀ x : LinearMap.range (P_op n k), x.val = (bR.repr x i₀) • (bR i₀).val := by
   intro x
   have hsum := congrArg Subtype.val (bR.sum_repr x)
   rw [AddSubmonoidClass.coe_finsetSum] at hsum
   rw [𝒦 i₀] at hsum
   . simpa using hsum.symm
   . intro i _ hi
     exfalso
     apply hi
     ext
     omega
   . intro h; exact absurd (𝒣 i₀) h
 have hp_mem : proj n k ∈ LinearMap.range (P_op n k) := ⟨proj n k, P_op_proj hn k⟩
 have hp_eq : proj n k = (bR.repr ⟨proj n k, hp_mem⟩ i₀) • (bR i₀).val := huniq ⟨proj n k, hp_mem⟩
 have hA_eq : A = (bR.repr ⟨A, hA⟩ i₀) • (bR i₀).val := huniq ⟨A, hA⟩
 have hp_ne : proj n k ≠ 0 := by
   intro h0
   have htr := trace_proj hn k
   rw [h0,Matrix.trace_zero] at htr
   have hpos : (0 : ℚ) < (𝒜 (n - 1) k : ℚ) := by exact_mod_cast 𝕳 (by omega : k <= n - 1)
   linarith
 have hcp_ne : bR.repr ⟨proj n k, hp_mem⟩ i₀ ≠ 0 := by
   intro hc0
   apply hp_ne
   rw [hp_eq,hc0,zero_smul]
 refine ⟨bR.repr ⟨A, hA⟩ i₀ / bR.repr ⟨proj n k, hp_mem⟩ i₀, ?_⟩
 calc A = (bR.repr ⟨A, hA⟩ i₀) • (bR i₀).val := hA_eq
   _ = (bR.repr ⟨A, hA⟩ i₀ / bR.repr ⟨proj n k, hp_mem⟩ i₀) •
         ((bR.repr ⟨proj n k, hp_mem⟩ i₀) • (bR i₀).val) := by
       rw [smul_smul,div_mul_cancel₀ _ hcp_ne]
   _ = (bR.repr ⟨A, hA⟩ i₀ / bR.repr ⟨proj n k, hp_mem⟩ i₀) • proj n k := by rw [<- hp_eq]
lemma hook_char_conv {n : ℕ} (hn : 1 <= n) (k : ℕ) (hk : k < n)
   (π τ : Equiv.Perm (Fin n)) :
   (∑ g : Equiv.Perm (Fin n), ((P_poly (permPart (π * g * τ⁻¹ * g⁻¹))).coeff k : ℚ)) =
   (n.factorial : ℚ) * ((P_poly (permPart π)).coeff k : ℚ) * ((P_poly (permPart τ)).coeff k : ℚ) /
     (𝒜 (n - 1) k : ℚ) := by
 have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓫 n
 have hch : (𝒜          (n - 1) k : ℚ) ≠ 0 := by exact_mod_cast 𝔓            (𝕳              (by omega : k <= n - 1))
 let T := P_op n k (Rmat n k τ⁻¹)
 have hT_simp : T = (1 / (n.factorial : ℚ)) •
     ∑ g : Equiv.Perm (Fin n), proj n k * Rmat n k (g * τ⁻¹ * g⁻¹) := by
   dsimp only [T,P_op,LinearMap.coe_mk,AddHom.coe_mk]
   congr 1
   refine 𝒠 rfl fun g _ => ?_
   calc (proj n k * Rmat n k g) * Rmat n k τ⁻¹ * (Rmat n k g⁻¹ * proj n k)
       = proj n k * (Rmat n k g * Rmat n k τ⁻¹ * Rmat n k g⁻¹) * proj n k := by simp [𝒱]
     _ = proj n k * Rmat n k (g * τ⁻¹ * g⁻¹) * proj n k := by simp [Rmat_mul]
     _ = proj n k * (proj n k * Rmat n k (g * τ⁻¹ * g⁻¹)) := by rw [𝒱,proj_comm_Rmat]
     _ = (proj n k * proj n k) * Rmat n k (g * τ⁻¹ * g⁻¹) := by simp [𝒱]
     _ = proj n k * Rmat n k (g * τ⁻¹ * g⁻¹) := by rw [proj_idem hn]
 obtain ⟨c, hc⟩ := rng_Pop hn k hk ⟨Rmat n k τ⁻¹, rfl⟩
 have htrT : 𝓄            T = ((P_poly (permPart τ)).coeff k : ℚ) := by
   rw [hT_simp,𝔦,Ğ]
   have hterm : ∀ g : Equiv.Perm (Fin n), 𝓄 (proj n k * Rmat n k (g * τ⁻¹ * g⁻¹)) = ((P_poly (permPart τ)).coeff k : ℚ) := by
     intro g
     calc 𝓄 (proj n k * Rmat n k (g * τ⁻¹ * g⁻¹))
         = 𝓄 (Rmat n k g * (proj n k * Rmat n k τ⁻¹ * Rmat n k g⁻¹)) := by
           congr 1
           rw [Rmat_mul,Rmat_mul,<- 𝒱,<- 𝒱,proj_comm_Rmat]
           simp [𝒱]
       _ = 𝓄 ((proj n k * Rmat n k τ⁻¹ * Rmat n k g⁻¹) * Rmat n k g) := 𝔤 _ _
       _ = 𝓄 (proj n k * Rmat n k τ⁻¹) := by
           congr 1
           rw [𝒱,<- Rmat_mul,inv_mul_cancel,Rmat_one,mul_one]
       _ = 𝓄 ((proj n k * Rmat n k τ⁻¹)ᵀ) := (𝖟 _).symm
       _ = 𝓄 (Rmat n k τ * proj n k) := by rw [𝔩,proj_transpose,Rmat_transpose,inv_inv]
       _ = 𝓄 (proj n k * Rmat n k τ) := 𝔤 _ _
       _ = ((P_poly (permPart τ)).coeff k : ℚ) := trace_proj_mul_Rmat hn k τ
   simp_rw [hterm]
   rw [𝓃,𝓙,𝓧,𝒷, nsmul_eq_mul,smul_eq_mul]
   field_simp [hnf]
 have hc_val : c = ((P_poly (permPart τ)).coeff k : ℚ) / (𝒜 (n - 1) k : ℚ) := by
   have htr := congrArg 𝓄 hc
   rw [htrT,𝔦,smul_eq_mul,trace_proj hn k] at htr
   field_simp [hch]
   linarith
 have hmul := congrArg (fun M => 𝓄 (Rmat n k π * M)) hc
 have hL : 𝓄 (Rmat n k π * T) = (1 / (n.factorial : ℚ)) * ∑ g : Equiv.Perm (Fin n), ((P_poly (permPart (π * g * τ⁻¹ * g⁻¹))).coeff k : ℚ) := by
   rw [hT_simp,𝔆,𝔦,𝓍,Ğ,smul_eq_mul]
   congr 1
   refine 𝒠 rfl fun g _ => ?_
   rw [<- 𝒱,<- proj_comm_Rmat,𝒱,<- Rmat_mul, trace_proj_mul_Rmat hn]
   simp [mul_assoc]
 have hR : 𝓄 (Rmat n k π * (c • proj n k)) = c * ((P_poly (permPart π)).coeff k : ℚ) := by
   rw [𝔆,𝔦,smul_eq_mul,𝔤, trace_proj_mul_Rmat hn]
 rw [hL,hR,hc_val] at hmul
 have hmul' := congrArg (fun x => (n.factorial : ℚ) * x) hmul
 rw [<- mul_assoc] at hmul'
 have hcancel : (n.factorial : ℚ) * (1 / (n.factorial : ℚ)) = 1 := by field_simp [hnf]
 rw [hcancel,one_mul] at hmul'
 rw [hmul']
 ring
lemma cycleType_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
   [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
   (Equiv.permCongr e σ).cycleType = σ.cycleType := by
 have hsupp : ∀ f : Equiv.Perm α, (Equiv.permCongr e f).support = f.support.image e := by
   intro f
   ext y
   simp only [Equiv.Perm.mem_support,𝒩,Equiv.permCongr_apply]
   constructor
   . intro hy
     refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
     intro hf
     apply hy
     rw [hf,e.apply_symm_apply]
   . rintro ⟨x, hx, rfl⟩
     simp only [e.symm_apply_apply]
     intro h
     exact hx (e.injective h)
 have hmul : ∀ g₁ g₂ : Equiv.Perm α, Equiv.permCongr e (g₁ * g₂) = Equiv.permCongr e g₁ * Equiv.permCongr e g₂ := by
   intro g₁ g₂; ext y; simp [Equiv.permCongr_apply]
 have hinv : ∀ g : Equiv.Perm α, Equiv.permCongr e g⁻¹ = (Equiv.permCongr e g)⁻¹ := by
   intro g
   apply eq_inv_of_mul_eq_one_left
   rw [<- hmul,inv_mul_cancel]
   ext y; simp [Equiv.permCongr_apply]
 have hzpow : ∀ (f : Equiv.Perm α) (j : ℤ), (Equiv.permCongr e f) ^ j = Equiv.permCongr e (f ^ j) := by
   intro f j
   induction j using 𝕀 with
   | zero => ext y; simp [Equiv.permCongr_apply]
   | succ k ih => rw [_root_.zpow_add,zpow_one,_root_.zpow_add,zpow_one,hmul,ih]
   | pred k ih => rw [sub_eq_add_neg,_root_.zpow_add,zpow_neg_one,_root_.zpow_add,zpow_neg_one, hmul,hinv,ih]
 have hcyc : ∀ f : Equiv.Perm α, (Equiv.permCongr e f).IsCycle ↔ f.IsCycle := by
   intro f
   constructor
   . rintro ⟨y, hy, hsc⟩
     refine ⟨e.symm y, ?_, ?_⟩
     . intro hf; apply hy; simp [Equiv.permCongr_apply,hf]
     . intro z hz
       have hze : (Equiv.permCongr e f) (e z) ≠ e z := by intro h; apply hz; exact e.injective (by simpa [Equiv.permCongr_apply] using h)
       rcases hsc hze with ⟨i, hi⟩
       refine ⟨i, ?_⟩
       rw [hzpow,Equiv.permCongr_apply] at hi
       exact e.injective hi
   . rintro ⟨x, hx, hsc⟩
     refine ⟨e x, ?_, ?_⟩
     . intro h; exact hx (e.injective (by simpa [Equiv.permCongr_apply] using h))
     . intro z hz
       have hze : f (e.symm z) ≠ e.symm z := by intro h; apply hz; simp [Equiv.permCongr_apply,h]
       rcases hsc hze with ⟨i, hi⟩
       refine ⟨i, ?_⟩
       rw [hzpow,Equiv.permCongr_apply,e.symm_apply_apply,hi,e.apply_symm_apply]
 have hcf : (Equiv.permCongr e σ).cycleFactorsFinset = σ.cycleFactorsFinset.image (Equiv.permCongr e) := by
   ext d
   simp only [Equiv.Perm.mem_cycleFactorsFinset_iff,𝒩]
   constructor
   . rintro ⟨hd, hag⟩
     refine ⟨Equiv.permCongr e.symm d, ⟨?_, ?_⟩, by ext y; simp⟩
     . have h1 := (hcyc (Equiv.permCongr e.symm d)).1
       have heq : Equiv.permCongr e (Equiv.permCongr e.symm d) = d := by ext y; simp
       rw [heq] at h1
       exact h1 hd
     . intro a ha
       have hea : e a ∈ d.support := by
         have := hsupp (Equiv.permCongr e.symm d)
         have heq : Equiv.permCongr e (Equiv.permCongr e.symm d) = d := by ext y; simp
         rw [heq] at this
         rw [this]
         exact 𝓇 e ha
       have h1 := hag (e a) hea
       simp only [Equiv.permCongr_apply,e.symm_apply_apply] at h1 ⊢
       simpa using congrArg e.symm h1
   . rintro ⟨c, ⟨hc, hag⟩, rfl⟩
     refine ⟨(hcyc c).2 hc, ?_⟩
     intro y hy
     rw [hsupp c] at hy
     rcases 𝒩.1 hy with ⟨x, hx, rfl⟩
     simp [Equiv.permCongr_apply,hag x hx]
 rw [Equiv.Perm.cycleType_def,Equiv.Perm.cycleType_def,hcf]
 have hinj : 𝕄 (Equiv.permCongr e) := (Equiv.permCongr e).injective
 have hval : (σ.cycleFactorsFinset.image (Equiv.permCongr e)).val = σ.cycleFactorsFinset.val.map (Equiv.permCongr e) := 𝔎 (fun _ _ _ _ h => hinj h)
 rw [hval,𝓣]
 refine 𝕃 rfl fun c _ => ?_
 simp only [𝔔,hsupp c,𝒽 _ e.injective]
lemma cycleType_ofSubtype {α : Type*} [Fintype α] [DecidableEq α]
   (p : α -> Prop) [DecidablePred p] (f : Equiv.Perm {x // p x}) :
   (Equiv.Perm.ofSubtype f).cycleType = f.cycleType := by
 have hsupp : ∀ g : Equiv.Perm {x // p x}, (Equiv.Perm.ofSubtype g).support = g.support.image Subtype.val := by
   intro g
   ext x
   simp only [Equiv.Perm.mem_support,𝒩]
   constructor
   . intro hx
     by_cases hpx : p x
     . refine ⟨⟨x, hpx⟩, ?_, rfl⟩
       intro hg
       apply hx
       rw [Equiv.Perm.ofSubtype_apply_of_mem _ hpx,hg]
     . exfalso
       exact hx (Equiv.Perm.ofSubtype_apply_of_not_mem _ hpx)
   . rintro ⟨⟨x, hpx⟩, hx, rfl⟩
     rw [Equiv.Perm.ofSubtype_apply_of_mem _ hpx]
     intro h
     exact hx (Subtype.ext h)
 have hcyc : ∀ g : Equiv.Perm {x // p x}, (Equiv.Perm.ofSubtype g).IsCycle ↔ g.IsCycle := by
   intro g
   constructor
   . rintro ⟨x, hx, hsc⟩
     have hpx : p x := by
       by_contra hnp
       exact hx (Equiv.Perm.ofSubtype_apply_of_not_mem _ hnp)
     refine ⟨⟨x, hpx⟩, fun hg => hx (by rw [Equiv.Perm.ofSubtype_apply_of_mem _ hpx,hg]), ?_⟩
     intro y hy
     have hy' : Equiv.Perm.ofSubtype g y.1 ≠ y.1 := fun h => hy (Subtype.ext (by rwa [Equiv.Perm.ofSubtype_apply_of_mem _ y.2] at h))
     rcases hsc hy' with ⟨i, hi⟩
     refine ⟨i, Subtype.ext ?_⟩
     have hm : (Equiv.Perm.ofSubtype g) ^ i = Equiv.Perm.ofSubtype (g ^ i) := (map_zpow Equiv.Perm.ofSubtype g i).symm
     rw [hm,Equiv.Perm.ofSubtype_apply_of_mem _ hpx] at hi
     exact hi
   . rintro ⟨x, hx, hsc⟩
     refine ⟨x.1, fun h => hx (Subtype.ext (by rwa [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] at h)), ?_⟩
     intro y hy
     have hpy : p y := by
       by_contra hnp
       exact hy (Equiv.Perm.ofSubtype_apply_of_not_mem _ hnp)
     have hy' : g ⟨y, hpy⟩ ≠ ⟨y, hpy⟩ := fun h => hy (by rw [Equiv.Perm.ofSubtype_apply_of_mem _ hpy,h])
     rcases hsc hy' with ⟨i, hi⟩
     refine ⟨i, ?_⟩
     have hm : (Equiv.Perm.ofSubtype g) ^ i = Equiv.Perm.ofSubtype (g ^ i) := (map_zpow Equiv.Perm.ofSubtype g i).symm
     rw [hm,Equiv.Perm.ofSubtype_apply_of_mem _ x.2,hi]
 have hcf : (Equiv.Perm.ofSubtype f).cycleFactorsFinset = f.cycleFactorsFinset.image Equiv.Perm.ofSubtype := by
   ext d
   simp only [Equiv.Perm.mem_cycleFactorsFinset_iff,𝒩]
   constructor
   . rintro ⟨hd, hag⟩
     have hsubp : ∀ x ∈ d.support, p x := by
       intro x hx
       by_contra hnp
       have h1 := hag x hx
       have h2 : Equiv.Perm.ofSubtype f x = x := Equiv.Perm.ofSubtype_apply_of_not_mem _ hnp
       exact Equiv.Perm.mem_support.1 hx (h1.trans h2)
     have hdin : ∀ x, p (d x) ↔ p x := by
       intro x
       by_cases hx : x ∈ d.support
       . have hdx : d x ∈ d.support := by
           rw [Equiv.Perm.mem_support]
           intro h; exact Equiv.Perm.mem_support.1 hx (d.injective h)
         exact ⟨fun _ => hsubp x hx, fun _ => hsubp (d x) hdx⟩
       . have hdx : d x = x := by by_contra h; exact hx (Equiv.Perm.mem_support.2 h)
         rw [hdx]
     let g := d.subtypePerm hdin
     have hof : Equiv.Perm.ofSubtype g = d := by
       apply Equiv.Perm.ext
       intro x
       by_cases hpx : p x
       . rw [Equiv.Perm.ofSubtype_apply_of_mem _ hpx]; rfl
       . have hnx : x ∉ d.support := fun hx => hpx (hsubp x hx)
         have hdx : d x = x := by by_contra h; exact hnx (Equiv.Perm.mem_support.2 h)
         rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hpx,hdx]
     refine ⟨g, ⟨(hcyc g).1 (hof.symm ▸ hd), ?_⟩, hof⟩
     intro a ha
     have ha' : a.1 ∈ d.support := by
       rw [<- hof,hsupp g]
       exact 𝓇 _ ha
     have h1 := hag a.1 ha'
     rw [<- hof,Equiv.Perm.ofSubtype_apply_of_mem _ a.2, Equiv.Perm.ofSubtype_apply_of_mem _ a.2] at h1
     exact Subtype.ext h1
   . rintro ⟨c, ⟨hc, hag⟩, rfl⟩
     refine ⟨(hcyc c).2 hc, ?_⟩
     intro x hx
     rw [hsupp c] at hx
     rcases 𝒩.1 hx with ⟨a, ha, rfl⟩
     rw [Equiv.Perm.ofSubtype_apply_of_mem _ a.2,Equiv.Perm.ofSubtype_apply_of_mem _ a.2, hag a ha]
 rw [Equiv.Perm.cycleType_def,Equiv.Perm.cycleType_def,hcf]
 have hinj : 𝕄 (Equiv.Perm.ofSubtype : Equiv.Perm {x // p x} -> Equiv.Perm α) := by
   intro g₁ g₂ h
   apply Equiv.Perm.ext
   intro x
   have h1 := congrArg (fun k => k x.1) h
   rw [Equiv.Perm.ofSubtype_apply_of_mem _ x.2,Equiv.Perm.ofSubtype_apply_of_mem _ x.2] at h1
   exact Subtype.ext h1
 have hval : (f.cycleFactorsFinset.image Equiv.Perm.ofSubtype).val = f.cycleFactorsFinset.val.map Equiv.Perm.ofSubtype := 𝔎 (fun _ _ _ _ h => hinj h)
 rw [hval,𝓣]
 refine 𝕃 rfl fun c _ => ?_
 simp only [𝔔,hsupp c,𝒽 _ Subtype.val_injective]
lemma permPart_conj {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
   permPart (g * σ * g⁻¹) = permPart σ := by
 ext
 rw [pp_parts,pp_parts]
 have hcg : g * σ * g⁻¹ = Equiv.permCongr g σ := by ext x; simp
 rw [hcg,cycleType_permCongr]
 have hsc : (Equiv.permCongr g σ).support.card = σ.support.card := by rw [<- Equiv.Perm.sum_cycleType,<- Equiv.Perm.sum_cycleType,cycleType_permCongr]
 rw [hsc]
lemma cycleType_eq_of_permPart_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
   (h : permPart σ = permPart τ) : σ.cycleType = τ.cycleType := by
 have hp : (permPart σ).parts = (permPart τ).parts := congrArg Ņ h
 rw [pp_parts,pp_parts] at hp
 have hfilt := congrArg (𝕚 (2 <= ·)) hp
 have hge2 : ∀ f : Equiv.Perm (Fin n), f.cycleType.filter (2 <= ·) = f.cycleType := by
   intro f
   rw [𝔳]
   intro m hm
   rw [Equiv.Perm.cycleType_def] at hm
   rcases 𝕴.1 hm with ⟨c, hc, rfl⟩
   have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).1
   rcases hcyc with ⟨x, hx, _⟩
   have hx1 : x ∈ c.support := Equiv.Perm.mem_support.2 hx
   have hx2 : c x ∈ c.support := Equiv.Perm.mem_support.2 (fun h => hx (c.injective h))
   have hsub : ({x, c x} : Finset (Fin n)) ⊆ c.support := by
     intro z hz
     simp only [𝓁,𝒳] at hz
     rcases hz with rfl | rfl <;> assumption
   have hcard := 𝔯 hsub
   rw [Finset.card_pair (Ne.symm hx)] at hcard
   exact hcard
 have hrep : ∀ k : ℕ, (𝓉 k 1).filter (2 <= ·) = 0 := by
   intro k
   rw [𝖙]
   intro m hm
   rw [𝔄 hm]
   omega
 rw [𝕁,𝕁,hge2 σ,hge2 τ,hrep,hrep,add_zero,add_zero] at hfilt
 exact hfilt
lemma exists_conj_of_permPart_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
   (h : permPart σ = permPart τ) : ∃ g : Equiv.Perm (Fin n), g * σ * g⁻¹ = τ := by
 have hconj : IsConj σ τ := Equiv.Perm.isConj_iff_cycleType_eq.2 (cycleType_eq_of_permPart_eq h)
 exact isConj_iff.1 hconj
lemma ct_mul_disj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
   (hdisj : Disjoint σ.support τ.support) :
   (σ * τ).cycleType = σ.cycleType + τ.cycleType := by
 have hcf : (σ * τ).cycleFactorsFinset = σ.cycleFactorsFinset ∪ τ.cycleFactorsFinset := by
   ext d
   simp only [𝓊,Equiv.Perm.mem_cycleFactorsFinset_iff]
   constructor
   . rintro ⟨hd, hag⟩
     have hd_cyc : d.IsCycle := hd
     obtain ⟨x, hx, _⟩ := hd
     have hx_d : x ∈ d.support := Equiv.Perm.mem_support.2 hx
     have hx_st : (σ * τ) x ≠ x := by rw [<- hag x hx_d]; exact hx
     have hx_union : x ∈ σ.support \/ x ∈ τ.support := by
       by_contra hnot
       push Not at hnot
       have h1 : σ x = x := by by_contra h; exact hnot.1 (Equiv.Perm.mem_support.2 h)
       have h2 : τ x = x := by by_contra h; exact hnot.2 (Equiv.Perm.mem_support.2 h)
       exact hx_st (by simp [h1,h2])
     have hcomm : σ * τ = τ * σ := by
       ext z
       by_cases hz1 : z ∈ σ.support
       . have hz2 : z ∉ τ.support := 𝒯.1 hdisj hz1
         have hσz1 : σ z ∈ σ.support := Equiv.Perm.mem_support.2 (fun h => Equiv.Perm.mem_support.1 hz1 (σ.injective h))
         have hσz2 : σ z ∉ τ.support := 𝒯.1 hdisj hσz1
         have htz : τ z = z := by by_contra h; exact hz2 (Equiv.Perm.mem_support.2 h)
         have htσz : τ (σ z) = σ z := by by_contra h; exact hσz2 (Equiv.Perm.mem_support.2 h)
         simp [htz,htσz]
       . have hσz : σ z = z := by by_contra h; exact hz1 (Equiv.Perm.mem_support.2 h)
         by_cases hz2 : z ∈ τ.support
         . have hτz2 : τ z ∈ τ.support := Equiv.Perm.mem_support.2 (fun h => Equiv.Perm.mem_support.1 hz2 (τ.injective h))
           have hτz1 : τ z ∉ σ.support := 𝓅.1 hdisj hτz2
           have hστz : σ (τ z) = τ z := by by_contra h; exact hτz1 (Equiv.Perm.mem_support.2 h)
           simp [hσz,hστz]
         . have htz : τ z = z := by by_contra h; exact hz2 (Equiv.Perm.mem_support.2 h)
           simp [hσz,htz]
     rcases hx_union with hxσ | hxτ
     . left
       refine ⟨hd_cyc, ?_⟩
       intro y hy
       have hsc : d.SameCycle x y := hd_cyc.sameCycle hx (Equiv.Perm.mem_support.1 hy)
       rcases hsc with ⟨i, rfl⟩
       have hstep : ∀ j : ℤ, ((σ * τ) ^ j) x ∈ σ.support /\ ((σ * τ) ^ j) x = (σ ^ j) x := by
         intro j
         induction j using 𝕀 with
         | zero => simp [hxσ]
         | succ k ih =>
           rcases ih with ⟨hm, heq⟩
           have hnt : ((σ * τ) ^ (k : ℤ)) x ∉ τ.support := 𝒯.1 hdisj hm
           have ht : τ (((σ * τ) ^ (k : ℤ)) x) = ((σ * τ) ^ (k : ℤ)) x := by by_contra h; exact hnt (Equiv.Perm.mem_support.2 h)
           rw [add_comm,zpow_add,zpow_one,zpow_add,zpow_one,Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ht]
           exact ⟨Equiv.Perm.mem_support.2 (fun h => Equiv.Perm.mem_support.1 hm (σ.injective h)),
             congrArg σ heq⟩
         | pred k ih =>
           rcases ih with ⟨hm, heq⟩
           have hinv_m : σ⁻¹ (((σ * τ) ^ (-(k : ℤ))) x) ∈ σ.support := by
             rw [Equiv.Perm.mem_support]
             intro h; apply Equiv.Perm.mem_support.1 hm
             have h2 := congrArg σ h; simpa using h2
           have hnt2 : σ⁻¹ (((σ * τ) ^ (-(k : ℤ))) x) ∉ τ.support := 𝒯.1 hdisj hinv_m
           have ht2 : τ⁻¹ (σ⁻¹ (((σ * τ) ^ (-(k : ℤ))) x)) = σ⁻¹ (((σ * τ) ^ (-(k : ℤ))) x) := by
             have h1 : τ (σ⁻¹ (((σ * τ) ^ (-(k : ℤ))) x)) = σ⁻¹ (((σ * τ) ^ (-(k : ℤ))) x) := by by_contra h; exact hnt2 (Equiv.Perm.mem_support.2 h)
             have h2 := congrArg (⇑(τ⁻¹ : Equiv.Perm (Fin n))) h1; simpa using h2.symm
           rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,zpow_add,zpow_neg_one, mul_inv_rev,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ht2]
           exact ⟨hinv_m, congrArg (⇑(σ⁻¹ : Equiv.Perm (Fin n))) heq⟩
       have hyσ : (d ^ i) x ∈ σ.support := by
         rw [(cycle_zpow_agree (σ * τ) d hag hx_d i).2]
         exact (hstep i).1
       have hyt : τ ((d ^ i) x) = (d ^ i) x := by
         by_contra h
         exact 𝒯.1 hdisj hyσ (Equiv.Perm.mem_support.2 h)
       have h1 := hag ((d ^ i) x) hy
       simp only [Equiv.Perm.mul_apply,hyt] at h1
       exact h1
     . right
       refine ⟨hd_cyc, ?_⟩
       intro y hy
       have hsc : d.SameCycle x y := hd_cyc.sameCycle hx (Equiv.Perm.mem_support.1 hy)
       rcases hsc with ⟨i, rfl⟩
       have hstep : ∀ j : ℤ, ((τ * σ) ^ j) x ∈ τ.support /\ ((τ * σ) ^ j) x = (τ ^ j) x := by
         intro j
         induction j using 𝕀 with
         | zero => simp [hxτ]
         | succ k ih =>
           rcases ih with ⟨hm, heq⟩
           have hns : ((τ * σ) ^ (k : ℤ)) x ∉ σ.support := 𝓅.1 hdisj hm
           have hs : σ (((τ * σ) ^ (k : ℤ)) x) = ((τ * σ) ^ (k : ℤ)) x := by by_contra h; exact hns (Equiv.Perm.mem_support.2 h)
           rw [add_comm,zpow_add,zpow_one,zpow_add,zpow_one,Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hs]
           exact ⟨Equiv.Perm.mem_support.2 (fun h => Equiv.Perm.mem_support.1 hm (τ.injective h)),
             congrArg τ heq⟩
         | pred k ih =>
           rcases ih with ⟨hm, heq⟩
           have hinv_m : τ⁻¹ (((τ * σ) ^ (-(k : ℤ))) x) ∈ τ.support := by
             rw [Equiv.Perm.mem_support]
             intro h; apply Equiv.Perm.mem_support.1 hm
             have h2 := congrArg τ h; simpa using h2
           have hns2 : τ⁻¹ (((τ * σ) ^ (-(k : ℤ))) x) ∉ σ.support := 𝓅.1 hdisj hinv_m
           have hs2 : σ⁻¹ (τ⁻¹ (((τ * σ) ^ (-(k : ℤ))) x)) = τ⁻¹ (((τ * σ) ^ (-(k : ℤ))) x) := by
             have h1 : σ (τ⁻¹ (((τ * σ) ^ (-(k : ℤ))) x)) = τ⁻¹ (((τ * σ) ^ (-(k : ℤ))) x) := by by_contra h; exact hns2 (Equiv.Perm.mem_support.2 h)
             have h2 := congrArg (⇑(σ⁻¹ : Equiv.Perm (Fin n))) h1; simpa using h2.symm
           rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,zpow_add,zpow_neg_one, mul_inv_rev,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hs2]
           exact ⟨hinv_m, congrArg (⇑(τ⁻¹ : Equiv.Perm (Fin n))) heq⟩
       have hyτ : (d ^ i) x ∈ τ.support := by
         rw [(cycle_zpow_agree (σ * τ) d hag hx_d i).2,hcomm]
         exact (hstep i).1
       have hys : σ ((d ^ i) x) = (d ^ i) x := by
         by_contra h
         exact 𝓅.1 hdisj hyτ (Equiv.Perm.mem_support.2 h)
       have h1 := hag ((d ^ i) x) hy
       rw [hcomm] at h1
       simp only [Equiv.Perm.mul_apply,hys] at h1
       exact h1
   . rintro (⟨hd, hag⟩ | ⟨hd, hag⟩)
     . refine ⟨hd, ?_⟩
       intro a ha
       have haσ : a ∈ σ.support := by
         rw [Equiv.Perm.mem_support,<- hag a ha]
         exact Equiv.Perm.mem_support.1 ha
       have hta : τ a = a := by by_contra h; exact 𝒯.1 hdisj haσ (Equiv.Perm.mem_support.2 h)
       rw [Equiv.Perm.mul_apply,hta,hag a ha]
     . refine ⟨hd, ?_⟩
       intro a ha
       have haτ : a ∈ τ.support := by
         rw [Equiv.Perm.mem_support,<- hag a ha]
         exact Equiv.Perm.mem_support.1 ha
       have hτaτ : τ a ∈ τ.support := Equiv.Perm.mem_support.2 (fun h => Equiv.Perm.mem_support.1 haτ (τ.injective h))
       have hσ : σ (τ a) = τ a := by by_contra h; exact 𝓅.1 hdisj hτaτ (Equiv.Perm.mem_support.2 h)
       rw [Equiv.Perm.mul_apply,hσ,hag a ha]
 have hcf_disj : Disjoint σ.cycleFactorsFinset τ.cycleFactorsFinset := by
   rw [𝒯]
   intro c hc1 hc2
   rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc1 with ⟨hcyc, hag1⟩
   rcases Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc2 with ⟨_, hag2⟩
   rcases hcyc with ⟨x, hx, _⟩
   have hxC : x ∈ c.support := Equiv.Perm.mem_support.2 hx
   have hxσ : x ∈ σ.support := by rw [Equiv.Perm.mem_support,<- hag1 x hxC]; exact hx
   have hxτ : x ∈ τ.support := by rw [Equiv.Perm.mem_support,<- hag2 x hxC]; exact hx
   exact 𝒯.1 hdisj hxσ hxτ
 rw [Equiv.Perm.cycleType_def,Equiv.Perm.cycleType_def,Equiv.Perm.cycleType_def,hcf, <- Finset.disjUnion_eq_union _ _ hcf_disj]
 exact 𝕔 _ _ _
def prefixCycle (a m : ℕ) (ha : 0 < a) : Equiv.Perm (Fin (a + m)) where
 toFun i :=
   if i.val < a then
     ⟨(i.val + 1) % a, (𝒴 _ ha).trans_le (İ a m)⟩
   else i
 invFun i :=
   if i.val < a then
     ⟨(i.val + a - 1) % a, (𝒴 _ ha).trans_le (İ a m)⟩
   else i
 left_inv i := by
   dsimp
   by_cases h : i.val < a
   . have h1 : (i.val + 1) % a < a := 𝒴 _ ha
     rw [if_pos h]
     dsimp
     rw [if_pos h1]
     ext; dsimp
     by_cases h2 : i.val + 1 < a
     . rw [𝒰 h2]
       have : i.val + 1 + a - 1 = i.val + a := by omega
       rw [this,𝓸,𝒰 h]
     . have hi : i.val + 1 = a := by omega
       rw [hi,𝔰]
       have : 0 + a - 1 = a - 1 := by omega
       rw [this,𝒰 (by omega)]
       omega
   . simp [h]
 right_inv i := by
   dsimp
   by_cases h : i.val < a
   . have h1 : (i.val + a - 1) % a < a := 𝒴 _ ha
     rw [if_pos h]
     dsimp
     rw [if_pos h1]
     ext; dsimp
     by_cases h2 : i.val = 0
     . rw [h2]
       have hlt : 0 + a - 1 < a := by omega
       rw [𝒰 hlt]
       have heq : 0 + a - 1 + 1 = a := by omega
       rw [heq,𝔰]
     . have h3 : i.val + a - 1 = (i.val - 1) + a := by omega
       rw [h3,𝓸]
       have hlt : i.val - 1 < a := by omega
       rw [𝒰 hlt]
       have heq : i.val - 1 + 1 = i.val := by omega
       rw [heq,𝒰 h]
   . simp [h]
def suffixEquiv (a m : ℕ) : Fin m ≃ {i : Fin (a + m) // a <= i.val} where
 toFun j := ⟨⟨a + j.val, by omega⟩, by dsimp; omega⟩
 invFun i := ⟨i.val.val - a, by omega⟩
 left_inv j := by ext; simp
 right_inv i := by ext; simp; omega
lemma ex_perm_list : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) →
   ∃ σ : Equiv.Perm (Fin l.sum), (permPart σ).parts = (l : Multiset ℕ) := by
 intro l
 induction l with
 | nil =>
   intro _
   change ∃ σ : Equiv.Perm (Fin 0), (permPart σ).parts = 0
   refine ⟨1, ?_⟩
   rw [pp_parts,Equiv.Perm.cycleType_def]
   have hcf : (1 : Equiv.Perm (Fin 0)).cycleFactorsFinset = ∅ := by
     by_contra hne
     obtain ⟨c, hc⟩ := 𝖉.2 hne
     rcases (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).1 with ⟨x, _, _⟩
     exact Fin.elim0 x
   rw [hcf]
   simp
 | cons a l ih =>
   intro hpos
   have ha : 0 < a := hpos a (by simp)
   have hl : ∀ b ∈ l, 0 < b := fun b hb => hpos b (by simp [hb])
   obtain ⟨τ, hτ⟩ := ih hl
   let c := prefixCycle a l.sum ha
   let t := Equiv.Perm.ofSubtype (Equiv.permCongr (suffixEquiv a l.sum) τ)
   have hc_supp_sub : ∀ i ∈ c.support, i.val < a := by
     intro i hi
     by_contra hge
     exact Equiv.Perm.mem_support.1 hi (by simp [c,prefixCycle,hge])
   have ht_supp_sub : ∀ i ∈ t.support, a <= i.val := by
     intro i hi
     by_contra hlt
     have hnot : ¬ (a <= i.val) := hlt
     exact Equiv.Perm.mem_support.1 hi (Equiv.Perm.ofSubtype_apply_of_not_mem _ hnot)
   have hdisj : Disjoint c.support t.support := by
     rw [𝒯]
     intro i hi1 hi2
     have h1 := hc_supp_sub i hi1
     have h2 := ht_supp_sub i hi2
     omega
   have ht_ct : t.cycleType = τ.cycleType := by
     dsimp only [t]
     rw [cycleType_ofSubtype,cycleType_permCongr]
   have ht_sc : t.support.card = τ.support.card := by rw [<- Equiv.Perm.sum_cycleType,<- Equiv.Perm.sum_cycleType,ht_ct]
   change ∃ σ : Equiv.Perm (Fin (a + l.sum)), (permPart σ).parts = ((a :: l : List ℕ) : Multiset ℕ)
   refine ⟨c * t, ?_⟩
   rw [pp_parts,ct_mul_disj hdisj,ht_ct]
   have hst_sc : (c * t).support.card = c.support.card + τ.support.card := by rw [<- Equiv.Perm.sum_cycleType,ct_mul_disj hdisj, ē,Equiv.Perm.sum_cycleType,Equiv.Perm.sum_cycleType,ht_sc]
   rw [hst_sc]
   have hτ_parts : (l : Multiset ℕ) = τ.cycleType + 𝓉                  (l.sum - τ.support.card) 1 := by rw [<- hτ,pp_parts]
   have hτ_le : τ.support.card <= l.sum := by simpa [𝒷               ] using 𝕲                   τ.support
   by_cases ha1 : a = 1
   . subst ha1
     have hc1 : c = 1 := by
       apply Equiv.Perm.ext
       intro i
       dsimp [c,prefixCycle]
       by_cases h : i.val < 1
       . rw [if_pos h]; ext; dsimp; omega
       . rw [if_neg h]
     rw [hc1,Equiv.Perm.cycleType_one,zero_add,Equiv.Perm.support_one,𝕺, zero_add]
     change τ.cycleType + 𝓉 (1 + l.sum - τ.support.card) 1 = 1 ::ₘ (l : Multiset ℕ)
     have hsub : 1 + l.sum - τ.support.card = (l.sum - τ.support.card) + 1 := by omega
     rw [hsub,𝖎,hτ_parts]
     simp only [<- 𝖗]
     abel
   . have ha2 : 2 <= a := by omega
     have hc_supp : c.support = 𝒧.filter           (fun i : Fin (a + l.sum) => i.val < a) := by
       ext i
       simp only [Equiv.Perm.mem_support,𝒝,𝒣,true_and]
       constructor
       . intro hi
         by_contra hge
         exact hi (by simp [c,prefixCycle,hge])
       . intro hi heq
         have hv := congrArg Fin.val heq
         dsimp [c,prefixCycle] at hv
         rw [if_pos hi] at hv
         dsimp at hv
         by_cases h2 : i.val + 1 < a
         . rw [𝒰 h2] at hv; omega
         . have : i.val + 1 = a := by omega
           rw [this,𝔰] at hv; omega
     have hc_card : c.support.card = a := by
       rw [hc_supp]
       have hcard : (𝒧.filter fun i : Fin (a + l.sum) => i.val < a).card = (𝒧 : Finset (Fin a)).card := by
         symm
         refine 𝓷 (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_
         . intro j _; exact 𝒝.2 ⟨𝒣 _, j.isLt⟩
         . intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (a + l.sum) -> ℕ) h)
         . intro i hi; exact ⟨⟨i.val, (𝒝.1 hi).2⟩, 𝒣 _, rfl⟩
       rw [hcard,𝓙,𝒷]
     have hc_pow : ∀ (k : ℕ) (hk : k < a), (c ^ k) ⟨0, by omega⟩ = ⟨k, by omega⟩ := by
       intro k
       induction k with
       | zero => intro _; rfl
       | succ k ihk =>
         intro hk
         rw [pow_succ',Equiv.Perm.mul_apply,ihk (by omega)]
         ext; dsimp [c,prefixCycle]
         rw [if_pos (by omega)]
         dsimp
         rw [𝒰 hk]
     have hc_cyc : c.IsCycle := by
       refine ⟨⟨0, by omega⟩, ?_, ?_⟩
       . have h0 : (⟨0, by omega⟩ : Fin (a + l.sum)) ∈ c.support := by
           rw [hc_supp]
           exact 𝒝.2 ⟨𝒣 _, ha⟩
         exact Equiv.Perm.mem_support.1 h0
       . intro y hy
         have hy_mem : y ∈ c.support := Equiv.Perm.mem_support.2 hy
         rw [hc_supp] at hy_mem
         have hylt : y.val < a := (𝒝.1 hy_mem).2
         refine ⟨(y.val : ℤ), ?_⟩
         rw [zpow_natCast,hc_pow y.val hylt]
     rw [hc_cyc.cycleType,hc_card]
     change {a} + τ.cycleType + 𝓉 (a + l.sum - (a + τ.support.card)) 1 = a ::ₘ (l : Multiset ℕ)
     have hsub : a + l.sum - (a + τ.support.card) = l.sum - τ.support.card := by omega
     rw [hsub,hτ_parts]
     simp only [<- 𝖗]
     abel
lemma conjClass_nonempty {n : ℕ} (μ : 𝒢 n) :
   (conjClass μ).Nonempty := by
 let l := μ.parts.toList
 have hl_coe : (l : Multiset ℕ) = μ.parts := Multiset.coe_toList μ.parts
 have hl_sum : l.sum = n := by
   have := μ.parts_sum
   rw [<- hl_coe,Multiset.sum_coe] at this
   exact this
 have hl_pos : ∀ a ∈ l, 0 < a := by
   intro a ha
   have : a ∈ μ.parts := by rw [<- hl_coe]; exact Multiset.mem_coe.2 ha
   exact μ.parts_pos this
 obtain ⟨σ₀, hσ₀⟩ := ex_perm_list l hl_pos
 let e : Fin l.sum ≃ Fin n :=
   { toFun := Fin.cast hl_sum
     invFun := Fin.cast hl_sum.symm
     left_inv := fun _ => by ext; rfl
     right_inv := fun _ => by ext; rfl }
 let σ := Equiv.permCongr e σ₀
 refine ⟨σ, mem_conjClass_iff.2 ?_⟩
 have hsc : σ.support.card = σ₀.support.card := by rw [<- Equiv.Perm.sum_cycleType,<- Equiv.Perm.sum_cycleType,cycleType_permCongr]
 have hrep : n - σ₀.support.card = l.sum - σ₀.support.card := by omega
 apply ň
 calc (permPart σ).parts
     = σ.cycleType + 𝓉 (n - σ.support.card) 1 := pp_parts σ
   _ = σ₀.cycleType + 𝓉 (l.sum - σ₀.support.card) 1 := by rw [cycleType_permCongr,hsc,hrep]
   _ = (permPart σ₀).parts := (pp_parts σ₀).symm
   _ = (l : Multiset ℕ) := hσ₀
   _ = μ.parts := hl_coe
lemma sum_conj_eq_card_mul_sum_conjClass {n : ℕ} {μ : 𝒢 n}
   {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ conjClass μ) (f : Equiv.Perm (Fin n) -> ℚ) :
   ((conjClass μ).card : ℚ) * (∑ g : Equiv.Perm (Fin n), f (g * τ * g⁻¹)) = (n.factorial : ℚ) * ∑ ρ ∈ conjClass μ, f ρ := by
 have hmap : ∀ g : Equiv.Perm (Fin n), g * τ * g⁻¹ ∈ conjClass μ := by
   intro g
   rw [mem_conjClass_iff,permPart_conj]
   exact mem_conjClass_iff.1 hτ
 let fiber (ρ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) := 𝒧.filter fun g => g * τ * g⁻¹ = ρ
 have hcard_eq : ∀ ρ ∈ conjClass μ, (fiber ρ).card = (fiber τ).card := by
   intro ρ hρ
   have heq : permPart τ = permPart ρ := (mem_conjClass_iff.1 hτ).trans (mem_conjClass_iff.1 hρ).symm
   obtain ⟨h, hh⟩ := exists_conj_of_permPart_eq heq
   symm
   refine 𝓷 (fun g _ => h * g) ?_ ?_ ?_
   . intro g hg
     have hg' : g * τ * g⁻¹ = τ := (𝒝.1 hg).2
     refine 𝒝.2 ⟨𝒣 _, ?_⟩
     calc h * g * τ * (h * g)⁻¹ = h * (g * τ * g⁻¹) * h⁻¹ := by group
       _ = h * τ * h⁻¹ := by rw [hg']
       _ = ρ := hh
   . intro g₁ _ g₂ _ heq'
     exact mul_left_cancel heq'
   . intro g hg
     have hg' : g * τ * g⁻¹ = ρ := (𝒝.1 hg).2
     refine ⟨h⁻¹ * g, 𝒝.2 ⟨𝒣 _, ?_⟩, by group⟩
     calc h⁻¹ * g * τ * (h⁻¹ * g)⁻¹ = h⁻¹ * (g * τ * g⁻¹) * h := by group
       _ = h⁻¹ * ρ * h := by rw [hg']
       _ = h⁻¹ * (h * τ * h⁻¹) * h := by rw [hh]
       _ = τ := by group
 have hfact : (conjClass μ).card * (fiber τ).card = n.factorial := by
   have h1 := Finset.card_eq_sum_card_fiberwise (s := (𝒧           : Finset (Equiv.Perm (Fin n))))
     (t := conjClass μ) (f := fun g => g * τ * g⁻¹) (fun g _ => hmap g)
   rw [𝓙,𝓧,𝒷] at h1
   rw [h1]
   have h2 : (∑ ρ ∈ conjClass μ, (fiber ρ).card) = ∑ _ρ ∈ conjClass μ, (fiber τ).card := 𝒠 rfl fun ρ hρ => hcard_eq ρ hρ
   change (conjClass μ).card * (fiber τ).card = ∑ ρ ∈ conjClass μ, (fiber ρ).card
   rw [h2,𝓃,smul_eq_mul]
 have hfib : (∑ g : Equiv.Perm (Fin n), f (g * τ * g⁻¹)) = ((fiber τ).card : ℚ) * ∑ ρ ∈ conjClass μ, f ρ := by
   rw [<- 𝔸 (fun g _ => hmap g) (fun g => f (g * τ * g⁻¹))]
   have hterm : ∀ ρ ∈ conjClass μ, (∑ g ∈ fiber ρ, f (g * τ * g⁻¹)) = ((fiber τ).card : ℚ) * f ρ := by
     intro ρ hρ
     have hcongr : (∑ g ∈ fiber ρ, f (g * τ * g⁻¹)) = ∑ _g ∈ fiber ρ, f ρ := 𝒠 rfl fun g hg => by rw [(𝒝.1 hg).2]
     rw [hcongr,𝓃,hcard_eq ρ hρ,nsmul_eq_mul]
   rw [𝒠 rfl hterm,<- 𝓍]
 rw [hfib,<- mul_assoc]
 congr 1
 exact_mod_cast hfact
noncomputable def rep {n : ℕ} (ν : 𝒢 n) : Equiv.Perm (Fin n) := (conjClass_nonempty ν).choose
lemma rep_mem {n : ℕ} (ν : 𝒢 n) : rep ν ∈ conjClass ν := (conjClass_nonempty ν).choose_spec
def pairCount {n : ℕ} (lam μ : 𝒢 n) (π : Equiv.Perm (Fin n)) : ℕ := ((conjClass lam ×ˢ conjClass μ).filter fun p => p.1 * p.2 = π).card
lemma pairCount_conj {n : ℕ} (lam μ : 𝒢 n) (g π : Equiv.Perm (Fin n)) :
   pairCount lam μ (g * π * g⁻¹) = pairCount lam μ π := by
 unfold pairCount
 symm
 refine 𝓷 (fun p _ => (g * p.1 * g⁻¹, g * p.2 * g⁻¹)) ?_ ?_ ?_
 . intro p hp
   rcases 𝒝.1 hp with ⟨hprod, hmul⟩
   rcases 𝒲.1 hprod with ⟨hp1, hp2⟩
   refine 𝒝.2 ⟨𝒲.2 ?_, ?_⟩
   . exact ⟨mem_conjClass_iff.2 (by rw [permPart_conj]; exact mem_conjClass_iff.1 hp1), mem_conjClass_iff.2 (by rw [permPart_conj]; exact mem_conjClass_iff.1 hp2)⟩
   . calc g * p.1 * g⁻¹ * (g * p.2 * g⁻¹) = g * (p.1 * p.2) * g⁻¹ := by group
       _ = g * π * g⁻¹ := by rw [hmul]
 . intro p₁ _ p₂ _ heq
   have e1 := Prod.mk.inj heq |>.1
   have e2 := Prod.mk.inj heq |>.2
   have h1 : p₁.1 = p₂.1 := by
     have := congrArg (fun x => g⁻¹ * x * g) e1; simpa [mul_assoc] using this
   have h2 : p₁.2 = p₂.2 := by
     have := congrArg (fun x => g⁻¹ * x * g) e2; simpa [mul_assoc] using this
   exact Prod.ext h1 h2
 . intro q hq
   rcases 𝒝.1 hq with ⟨hprod, hmul⟩
   rcases 𝒲.1 hprod with ⟨hq1, hq2⟩
   refine ⟨(g⁻¹ * q.1 * g, g⁻¹ * q.2 * g), 𝒝.2 ⟨𝒲.2 ?_, ?_⟩, ?_⟩
   . have h1 : permPart (g⁻¹ * q.1 * g) = lam := by
       simpa using (permPart_conj g⁻¹ q.1).trans (mem_conjClass_iff.1 hq1)
     have h2 : permPart (g⁻¹ * q.2 * g) = μ := by simpa using (permPart_conj g⁻¹ q.2).trans (mem_conjClass_iff.1 hq2)
     exact ⟨mem_conjClass_iff.2 h1, mem_conjClass_iff.2 h2⟩
   . calc g⁻¹ * q.1 * g * (g⁻¹ * q.2 * g) = g⁻¹ * (q.1 * q.2) * g := by group
       _ = g⁻¹ * (g * π * g⁻¹) * g := by rw [hmul]
       _ = π := by group
   . exact Prod.ext (by group) (by group)
lemma pairCount_eq_of_mem_conjClass {n : ℕ} (lam μ ν : 𝒢             n)
   {π : Equiv.Perm (Fin n)} (hπ : π ∈ conjClass ν) :
   pairCount lam μ π = pairCount lam μ (rep ν) := by
 have heq : permPart (rep ν) = permPart π := (mem_conjClass_iff.1 (rep_mem ν)).trans (mem_conjClass_iff.1 hπ).symm
 obtain ⟨g, hg⟩ := exists_conj_of_permPart_eq heq
 rw [<- hg,pairCount_conj]
lemma pairCount_eq_filter_card {n : ℕ} (lam μ : 𝒢 n)
   (π : Equiv.Perm (Fin n)) :
   pairCount lam μ π = ((conjClass μ).filter fun β => π * β⁻¹ ∈ conjClass lam).card := by
 unfold pairCount
 refine 𝓷 (fun p _ => p.2) ?_ ?_ ?_
 . intro p hp
   rcases 𝒝.1 hp with ⟨hprod, hmul⟩
   rcases 𝒲.1 hprod with ⟨hp1, hp2⟩
   refine 𝒝.2 ⟨hp2, ?_⟩
   have h1 : π * p.2⁻¹ = p.1 := by rw [<- hmul]; group
   rw [h1]
   exact hp1
 . intro p₁ hp₁ p₂ hp₂ heq
   have hm1 := (𝒝.1 hp₁).2
   have hm2 := (𝒝.1 hp₂).2
   have h1 : p₁.1 = p₂.1 := by
     have : p₁.1 * p₁.2 = p₂.1 * p₁.2 := by rw [hm1,<- hm2,heq]
     exact mul_right_cancel this
   exact Prod.ext h1 heq
 . intro β hβ
   rcases 𝒝.1 hβ with ⟨hβμ, hαlam⟩
   refine ⟨(π * β⁻¹, β), 𝒝.2 ⟨𝒲.2 ⟨hαlam, hβμ⟩, by group⟩, rfl⟩
noncomputable def M_mat (n : ℕ) : Matrix (𝒢             n) (𝒢             n) ℤ := 𝒿         fun ν μ => (pairCount (𝓀                        n) μ (rep ν) : ℤ)
lemma isActionMatrix_M_mat (n : ℕ) :
   IsActionMatrix (𝓀 n) (M_mat n) := by
 intro μ
 set lam := 𝓀 n
 unfold classSum
 rw [𝔊]
 simp_rw [𝓍,MonoidAlgebra.single_mul_single,one_mul]
 rw [<- 𝕱]
 rw [<- 𝔸 (t := (𝒧 : Finset (Equiv.Perm (Fin n)))) (g := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => p.1 * p.2) (fun _ _ => 𝒣 _)]
 have hinner : ∀ π : Equiv.Perm (Fin n), (∑ p ∈ (conjClass lam ×ˢ conjClass μ).filter (fun p => p.1 * p.2 = π), MonoidAlgebra.single (p.1 * p.2) (1 : ℚ)) = (pairCount lam μ π : ℚ) • MonoidAlgebra.single π (1 : ℚ) := by
   intro π
   have hcongr :
       (∑ p ∈ (conjClass lam ×ˢ conjClass μ).filter (fun p => p.1 * p.2 = π), MonoidAlgebra.single (p.1 * p.2) (1 : ℚ)) =
       ∑ _p ∈ (conjClass lam ×ˢ conjClass μ).filter (fun p => p.1 * p.2 = π), MonoidAlgebra.single π (1 : ℚ) := 𝒠 rfl fun p hp => by rw [(𝒝.1 hp).2]
   rw [hcongr,𝓃,<- 𝕥 ℚ]
   rfl
 simp_rw [hinner]
 rw [<- 𝔸 (t := (𝒧 : Finset (𝒢 n))) (g := permPart) (fun _ _ => 𝒣 _)]
 refine 𝒠 rfl fun ν _ => ?_
 have hfilt : (𝒧.filter fun π : Equiv.Perm (Fin n) => permPart π = ν) = conjClass ν := by ext π; simp [mem_conjClass_iff]
 rw [hfilt,𝖆]
 refine 𝒠 rfl fun π hπ => ?_
 simp only [M_mat,𝒤,𝔘,pairCount_eq_of_mem_conjClass lam μ ν hπ,lam]
theorem actionMatrix_eq_HDC (n : ℕ) (hn : 2 <= n) :
   ∃ M : Matrix (𝒢 n) (𝒢 n) ℤ, IsActionMatrix (𝓀 n) M ∧
     M.map (𝒸 : ℤ -> ℚ) = (H_mat n).map (𝒸 : ℤ -> ℚ) * D_mat n * ((C_mat n).map (𝒸 : ℤ -> ℚ))ᵀ := by
 have hn1 : 1 <= n := by omega
 have hnQ : (n : ℚ) ≠ 0 := by positivity
 have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast 𝓫                     n
 refine ⟨M_mat n, isActionMatrix_M_mat n, ?_⟩
 ext ν μ
 rw [𝓥]
 simp only [M_mat,𝒤,𝔘]
 set π := rep ν
 set τ := rep μ
 set lam := 𝓀 n
 have hπ_part : permPart π = ν := mem_conjClass_iff.1 (rep_mem ν)
 have hτ_part : permPart τ = μ := mem_conjClass_iff.1 (rep_mem μ)
 have hcount : (pairCount lam μ π : ℚ) = ∑ β ∈ conjClass μ, if π * β⁻¹ ∈ conjClass lam then (1 : ℚ) else 0 := by
   rw [pairCount_eq_filter_card,<- 𝓳,𝓃,nsmul_eq_mul,mul_one]
 have havg := sum_conj_eq_card_mul_sum_conjClass (rep_mem μ)
   (fun β => if π * β⁻¹ ∈ conjClass lam then (1 : ℚ) else 0)
 rw [<- hcount] at havg
 have hstep :
     (n.factorial : ℚ) * (pairCount lam μ π : ℚ) = ((conjClass μ).card : ℚ) * (1 / (n : ℚ)) * ∑ k : Fin n, (-1 : ℚ) ^ k.val * ((n.factorial : ℚ) * ((P_poly ν).coeff k.val : ℚ) * ((P_poly μ).coeff k.val : ℚ) / (𝒜 (n - 1) k.val : ℚ)) := by
   rw [<- havg]
   have hinv : ∀ g : Equiv.Perm (Fin n), π * (g * rep μ * g⁻¹)⁻¹ = π * g * τ⁻¹ * g⁻¹ := fun g => by dsimp only [τ]; group
   have hlam : ∀ σ : Equiv.Perm (Fin n), (if σ ∈ conjClass lam then (1 : ℚ) else 0) = (1 / (n : ℚ)) * ∑ k : Fin n, (-1 : ℚ) ^ k.val * ((P_poly (permPart σ)).coeff k.val : ℚ) := indiscrete_indicator hn1
   simp_rw [hinv,hlam]
   rw [<- 𝓍,<- mul_assoc]
   congr 1
   rw [𝔛]
   refine 𝒠 rfl fun k _ => ?_
   rw [<- 𝓍,hook_char_conv hn1 k.val k.isLt π τ,hπ_part,hτ_part]
 have hLHS : (pairCount lam μ π : ℚ) = ∑ k : Fin n, ((P_poly ν).coeff k.val : ℚ) * (((-1 : ℚ) ^ k.val) / ((n : ℚ) * (𝒜 (n - 1) k.val : ℚ))) * (((conjClass μ).card : ℚ) * ((P_poly μ).coeff k.val : ℚ)) := by
   apply mul_left_cancel₀ hnf
   rw [hstep,𝓍,𝓍]
   refine 𝒠 rfl fun k _ => ?_
   have hch : (𝒜 (n - 1) k.val : ℚ) ≠ 0 := by exact_mod_cast 𝔓 (𝕳 (by omega : k.val <= n - 1))
   field_simp [hnQ,hch]
 rw [hLHS]
 rw [𝒨]
 refine 𝒠 rfl fun k _ => ?_
 rw [D_mat,𝓗]
 simp only [𝓘,𝓥,H_mat,C_mat,𝒤, 𝕣,𝔘]
end Mod1
namespace Mod2
open Matrix
theorem exists_unimodular_reduction {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
   (H : Matrix α (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) ℤ)
   (R : Matrix (Fin n) α ℤ) (L : Matrix α (Fin n) ℤ)
   (hRH : R * H = B) (hLB : L * B = H) (hdet : B.det ≠ 0) :
   ∃ (P : Matrix α α ℤ) (e : Fin n ↪ α), IsUnit P.det ∧
     (∀ (i j : Fin n), (P * H) (e i) j = B i j) ∧
     (∀ (a : α) (j : Fin n), a ∉ 𝓹 e -> (P * H) a j = 0) := by
 classical
 have hRLB : (R * L) * B = 1 * B := by rw [𝒱,hLB,hRH,𝖌]
 have hRL : R * L = 1 := by
   have h1 : (R * L) * (B * B.adjugate) = (1 : Matrix (Fin n) (Fin n) ℤ) * (B * B.adjugate) := by
     rw [<- 𝒱,<- 𝒱,hRLB]
   rw [Matrix.mul_adjugate,𝔆,ī, 𝔆,ī] at h1
   ext i j
   have h2 := congr_fun (congr_fun h1 i) j
   simp only [𝕑,smul_eq_mul] at h2
   exact mul_left_cancel₀ hdet h2
 let f : (α -> ℤ) →ₗ[ℤ] (Fin n -> ℤ) := ğ R
 let g : (Fin n -> ℤ) →ₗ[ℤ] (α -> ℤ) := ğ L
 have hfg : ∀ u : Fin n -> ℤ, f (g u) = u := by
   intro u
   change 𝖕 R (𝖕 L u) = u
   rw [Matrix.mulVec_mulVec,hRL,Matrix.one_mulVec]
 let K := LinearMap.ker f
 let π : (α -> ℤ) →ₗ[ℤ] K :=
   { toFun := fun x => ⟨x - g (f x), by simp [K,LinearMap.mem_ker,hfg]⟩
     map_add' := fun x y => by
       apply Subtype.ext
       ext a
       simp [map_add]
       ring
     map_smul' := fun r x => by
       apply Subtype.ext
       change r • x - g (f (r • x)) = r • (x - g (f x))
       rw [map_smul,map_smul,smul_sub] }
 have hπ_surj : Function.Surjective π := by
   rintro ⟨v, hv⟩
   refine ⟨v, ?_⟩
   apply Subtype.ext
   ext a
   have hfv : f v = 0 := LinearMap.mem_ker.mp hv
   simp [π,hfv]
 have : Module.Finite ℤ K := Module.Finite.of_surjective π hπ_surj
 have : Module.Free ℤ K := Module.free_of_finite_type_torsion_free'
 let bK := Module.Free.chooseBasis ℤ K
 let φ : ((Fin n -> ℤ) × K) ≃ₗ[ℤ] (α -> ℤ) :=
   { toFun := fun p => g p.1 + p.2.val
     invFun := fun x => (f x, π x)
     map_add' := fun p q => by
       ext a
       simp [map_add]
       ring
     map_smul' := fun r p => by
       change g (r • p.1) + r • p.2.val = r • (g p.1 + p.2.val)
       rw [map_smul,smul_add]
     left_inv := fun ⟨u, ⟨v, hv⟩⟩ => by
       have hfv : f v = 0 := LinearMap.mem_ker.mp hv
       apply Prod.ext
       . ext a
         simp [map_add,hfg,hfv]
       . apply Subtype.ext
         ext a
         simp [π,map_add,hfg,hfv]
     right_inv := fun x => by
       ext a
       simp [π] }
 let bAll := ((Pi.basisFun ℤ (Fin n)).prod bK).map φ
 have hcard : 𝒪 (Fin n ⊕ Module.Free.ChooseBasisIndex ℤ K) = 𝒪 α := by rw [<- Module.finrank_eq_card_basis bAll,Module.finrank_eq_card_basis (Pi.basisFun ℤ α)]
 let eqv := 𝔷 hcard
 let b : Module.Basis α ℤ (α -> ℤ) := bAll.reindex eqv
 let e : Fin n ↪ α := ⟨fun i => eqv (Sum.inl i), eqv.injective.comp Sum.inl_injective⟩
 let Q : Matrix α α ℤ := (Pi.basisFun ℤ α).toMatrix b
 let P : Matrix α α ℤ := b.toMatrix (Pi.basisFun ℤ α)
 have hPQ : P * Q = 1 := by
   ext c₁ c₂
   simp only [𝒨,P,Q,Module.Basis.toMatrix_apply,Pi.basisFun_repr, 𝓑]
   have hsum : ∑ a : α, (b c₂ a) • Pi.basisFun ℤ α a = b c₂ := by
     have h := (Pi.basisFun ℤ α).sum_repr (b c₂)
     simpa only [Pi.basisFun_repr] using h
   have hrepr := congr_arg (fun v => (b.repr v) c₁) hsum
   rw [map_sum] at hrepr
   simp only [map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul, Module.Basis.repr_self,Finsupp.single_apply] at hrepr
   rw [show (if c₁ = c₂ then (1 : ℤ) else 0) = if c₂ = c₁ then 1 else 0 by simp [eq_comm], <- hrepr]
   refine 𝒠 rfl fun a _ => mul_comm _ _
 have hPdet : IsUnit P.det := by
   refine isUnit_iff_exists_inv.mpr ⟨Q.det, ?_⟩
   rw [<- 𝒶,hPQ,𝓠]
 have hsingle : ∀ (i k : Fin n), Pi.basisFun ℤ (Fin n) i k = if i = k then 1 else 0 := by
   intro i k
   have h1 : ((Pi.basisFun ℤ (Fin n)).repr (Pi.basisFun ℤ (Fin n) i)) k = Pi.basisFun ℤ (Fin n) i k := by simp only [Pi.basisFun_repr]
   rw [<- h1,Module.Basis.repr_self,Finsupp.single_apply]
 have hQe : ∀ (a : α) (i : Fin n), Q a (e i) = L a i := by
   intro a i
   simp only [Q,Module.Basis.toMatrix_apply,Pi.basisFun_repr,b,Module.Basis.reindex_apply, e,𝕧,Equiv.symm_apply_apply,bAll,Module.Basis.map_apply]
   change (g (((Pi.basisFun ℤ (Fin n)).prod bK) (Sum.inl i)).1 + ((((Pi.basisFun ℤ (Fin n)).prod bK) (Sum.inl i)).2 : α -> ℤ)) a = L a i
   rw [Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd]
   change (𝖕 L (Pi.basisFun ℤ (Fin n) i) + 0) a = L a i
   simp
 have hPL : ∀ (c : α) (j : Fin n), (P * L) c j = if c = e j then 1 else 0 := by
   intro c j
   have h1 := congr_fun (congr_fun hPQ c) (e j)
   simp only [𝒨,𝓑] at h1 ⊢
   rw [<- h1]
   refine 𝒠 rfl fun a _ => ?_
   rw [hQe]
 refine ⟨P, e, hPdet, ?_, ?_⟩
 . intro i j
   rw [<- hLB,<- 𝒱,𝒨]
   simp only [hPL,e.injective.eq_iff,ite_mul,one_mul,zero_mul,𝓩, 𝒣,↓reduceIte]
 . intro a j ha
   rw [<- hLB,<- 𝒱,𝒨]
   refine 𝒬 fun k _ => ?_
   have hne : a ≠ e k := fun h => ha ⟨k, h.symm⟩
   simp [hPL,hne]
lemma neg_one_pow_mul_self {R : Type*} [Ring R] (a : ℕ) :
   (-1 : R) ^ a * (-1 : R) ^ a = 1 := by
 rw [<- pow_add,<- two_mul,pow_mul]
 simp
lemma neg_one_pow_sub_of_even {R : Type*} [Ring R] {a b : ℕ} (h : b <= a) (he : Even a) :
   (-1 : R) ^ (a - b) = (-1 : R) ^ b := by
 have h1 : (-1 : R) ^ (a - b) * (-1 : R) ^ b = 1 := by
   rw [<- pow_add,𝓮 h]
   exact he.neg_one_pow
 calc (-1 : R) ^ (a - b)
     = (-1 : R) ^ (a - b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [neg_one_pow_mul_self,mul_one]
   _ = ((-1 : R) ^ (a - b) * (-1 : R) ^ b) * (-1 : R) ^ b := by rw [mul_assoc]
   _ = (-1 : R) ^ b := by rw [h1,one_mul]
lemma neg_one_pow_sub_of_odd {R : Type*} [Ring R] {a b : ℕ} (h : b <= a) (ho : Odd a) :
   (-1 : R) ^ (a - b) = -((-1 : R) ^ b) := by
 have h1 : (-1 : R) ^ (a - b) * (-1 : R) ^ b = -1 := by
   rw [<- pow_add,𝓮 h]
   exact ho.neg_one_pow
 calc (-1 : R) ^ (a - b)
     = (-1 : R) ^ (a - b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [neg_one_pow_mul_self,mul_one]
   _ = ((-1 : R) ^ (a - b) * (-1 : R) ^ b) * (-1 : R) ^ b := by rw [mul_assoc]
   _ = -((-1 : R) ^ b) := by rw [h1,neg_one_mul]
lemma two_dvd_one_add_neg_one_pow (k : ℕ) : (2 : ℤ) ∣ (1 + (-1 : ℤ) ^ k) := by
 rcases 𝕨 k with hk | hk
 . rw [hk.neg_one_pow]; norm_num
 . rw [hk.neg_one_pow]; norm_num
lemma two_dvd_one_sub_neg_one_pow (k : ℕ) : (2 : ℤ) ∣ (1 - (-1 : ℤ) ^ k) := by
 rcases 𝕨 k with hk | hk
 . rw [hk.neg_one_pow]; norm_num
 . rw [hk.neg_one_pow]; norm_num
lemma multiset_exists_cons_of_ne_zero {α : Type*} [DecidableEq α] {s : Multiset α}
   (hs : s ≠ 0) : ∃ a t, s = a ::ₘ t := by
 obtain ⟨a, ha⟩ := 𝓬 hs
 exact ⟨a, s.erase a, (𝔪 ha).symm⟩
lemma sum_fin_odd {R : Type*} [AddCommMonoid R] (m : ℕ) (f : Fin (2 * m + 1) -> R) :
   ∑ r : Fin (2 * m + 1), f r = f ⟨0, by omega⟩ + (∑ j : Fin m, f ⟨j.val + 1, by have := j.isLt; omega⟩) + (∑ j : Fin m, f ⟨m + 1 + j.val, by have := j.isLt; omega⟩) := by
 let g : ℕ -> R := fun k => if h : k < 2 * m + 1 then f ⟨k, h⟩ else 0
 have h0 : ∑ r : Fin (2 * m + 1), f r = ∑ k ∈ 𝒞 (2 * m + 1), g k := by
   rw [<- Fin.sum_univ_eq_sum_range]
   refine 𝒠 rfl fun r _ => ?_
   simp only [g,r.isLt,↓reduceDIte]
 rw [h0]
 have h1 : 2 * m + 1 = (1 + m) + m := by omega
 conv_lhs => rw [h1]
 rw [𝔂,𝔂]
 simp only [𝕯]
 congr 1
 . congr 1
   rw [<- Fin.sum_univ_eq_sum_range]
   refine 𝒠 rfl fun j _ => ?_
   have hj' : j.val < m := j.isLt
   have hlt : 1 + j.val < 2 * m + 1 := by omega
   simp only [g,hlt,↓reduceDIte]
   exact congr_arg f (Fin.ext (by dsimp; omega))
 . rw [<- Fin.sum_univ_eq_sum_range]
   refine 𝒠 rfl fun j _ => ?_
   have hj' : j.val < m := j.isLt
   have hlt : 1 + m + j.val < 2 * m + 1 := by omega
   simp only [g,hlt,↓reduceDIte]
   exact congr_arg f (Fin.ext (by dsimp; omega))
lemma sum_fin_even {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 1 <= p)
   (f : Fin (2 * p) -> R) :
   ∑ r : Fin (2 * p), f r = f ⟨0, by omega⟩ + (∑ j : Fin p, f ⟨j.val + 1, by have := j.isLt; omega⟩) + (∑ j : Fin (p - 1), f ⟨p + 1 + j.val, by have := j.isLt; omega⟩) := by
 let g : ℕ -> R := fun k => if h : k < 2 * p then f ⟨k, h⟩ else 0
 have h0 : ∑ r : Fin (2 * p), f r = ∑ k ∈ 𝒞 (2 * p), g k := by
   rw [<- Fin.sum_univ_eq_sum_range]
   refine 𝒠 rfl fun r _ => ?_
   simp only [g,r.isLt,↓reduceDIte]
 rw [h0]
 have h1 : 2 * p = (1 + p) + (p - 1) := by omega
 conv_lhs => rw [h1]
 rw [𝔂,𝔂]
 simp only [𝕯]
 congr 1
 . congr 1
   . have hlt : 0 < 2 * p := by omega
     simp only [g,hlt,↓reduceDIte]
   . rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p := j.isLt
     have hlt : 1 + j.val < 2 * p := by omega
     simp only [g,hlt,↓reduceDIte]
     exact congr_arg f (Fin.ext (by dsimp; omega))
 . rw [<- Fin.sum_univ_eq_sum_range]
   refine 𝒠 rfl fun j _ => ?_
   have hj' : j.val < p - 1 := j.isLt
   have hlt : 1 + p + j.val < 2 * p := by omega
   simp only [g,hlt,↓reduceDIte]
   exact congr_arg f (Fin.ext (by dsimp; omega))
lemma sum_range_odd {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ -> R) :
   ∑ k ∈ 𝒞 (2 * m + 1), f k = f m + ∑ j ∈ 𝒞 m, (f j + f (2 * m - j)) := by
 have h1 : 2 * m + 1 = (m + 1) + m := by omega
 conv_lhs => rw [h1]
 rw [𝔂,𝓻,𝓐]
 have hrev : ∑ j ∈ 𝒞 m, f (m + 1 + j) = ∑ j ∈ 𝒞 m, f (2 * m - j) := by
   rw [<- 𝕖 (fun j => f (2 * m - j)) m]
   refine 𝒠 rfl fun j hj => ?_
   have hj' : j < m := 𝒡.mp hj
   congr 1
   omega
 rw [hrev,add_comm (∑ j ∈ 𝒞 m,f j),add_assoc]
lemma sum_range_even {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ -> R) :
   ∑ k ∈ 𝒞 (2 * p), f k = ∑ j ∈ 𝒞 p, (f j + f (2 * p - 1 - j)) := by
 have h1 : 2 * p = p + p := by omega
 conv_lhs => rw [h1]
 rw [𝔂,𝓐]
 congr 1
 rw [<- 𝕖 (fun j => f (2 * p - 1 - j)) p]
 refine 𝒠 rfl fun j hj => ?_
 have hj' : j < p := 𝒡.mp hj
 congr 1
 omega
lemma monic_X_add_one : (X + 1 : Polynomial ℤ).Monic := monic_X_add_C 1
noncomputable def geomAlt (a : ℕ) : Polynomial ℤ := ∑ j ∈ 𝒞 a, (-X : Polynomial ℤ) ^ j
lemma mul_geomAlt (a : ℕ) :
   (X + 1 : Polynomial ℤ) * geomAlt a = 1 - (-X) ^ a := by
 induction a with
 | zero => simp [geomAlt]
 | succ a ih =>
   rw [geomAlt,𝓻,mul_add]
   change (X + 1) * geomAlt a + (X + 1) * (-X) ^ a = _
   rw [ih,pow_succ]
   ring
lemma neg_X_pow_eq (j : ℕ) :
   (-X : Polynomial ℤ) ^ j = C ((-1 : ℤ) ^ j) * X ^ j := by
 rw [show (-X : Polynomial ℤ) = C (-1 : ℤ) * X by simp, mul_pow,<- map_pow]
lemma coeff_neg_X_pow (j k : ℕ) :
   ((-X : Polynomial ℤ) ^ j).coeff k = if k = j then (-1 : ℤ) ^ j else 0 := by
 rw [neg_X_pow_eq,coeff_C_mul,coeff_X_pow]
 split_ifs <;> simp
lemma coeff_geomAlt (a k : ℕ) :
   (geomAlt a).coeff k = if k < a then (-1 : ℤ) ^ k else 0 := by
 simp only [geomAlt,finsetSum_coeff,coeff_neg_X_pow,𝓩, 𝒡]
lemma eval_neg_one_geomAlt (a : ℕ) : (geomAlt a).eval (-1) = (a : ℤ) := by simp [geomAlt,eval_finsetSum]
lemma coeff_geomAlt_mul_one_sub (a b k : ℕ) :
   (geomAlt a * (1 - (-X : Polynomial ℤ) ^ b)).coeff k = (if k < a then (-1 : ℤ) ^ k else 0) -
     (if b <= k /\ k < a + b then (-1 : ℤ) ^ k else 0) := by
 have hexp : geomAlt a * (1 - (-X : Polynomial ℤ) ^ b) = geomAlt a - ∑ j ∈ 𝒞 a, (-X : Polynomial ℤ) ^ (j + b) := by
   rw [mul_sub,mul_one,geomAlt,𝔊]
   congr 1
   refine 𝒠 rfl fun j _ => ?_
   rw [pow_add]
 rw [hexp,coeff_sub,coeff_geomAlt,finsetSum_coeff]
 congr 1
 simp only [coeff_neg_X_pow]
 by_cases hk : b <= k /\ k < a + b
 . rw [if_pos hk]
   have hcongr : ∑ j ∈ 𝒞 a, (if k = j + b then (-1 : ℤ) ^ (j + b) else 0) = ∑ j ∈ 𝒞 a, (if j = k - b then (-1 : ℤ) ^ k else 0) := by
     refine 𝒠 rfl fun j _ => ?_
     by_cases hkj : k = j + b
     . have hj : j = k - b := by omega
       rw [if_pos hkj,if_pos hj,<- hkj]
     . have hj : j ≠ k - b := by omega
       rw [if_neg hkj,if_neg hj]
   rw [hcongr,𝓎,if_pos (𝒡.mpr (by omega))]
 . rw [if_neg hk]
   refine 𝒬 fun j hj => ?_
   have hj' : j < a := 𝒡.mp hj
   have hne : k ≠ j + b := by omega
   rw [if_neg hne]
lemma coeff_one_sub_mul_one_sub (a b k : ℕ) :
   (((1 : Polynomial ℤ) - (-X) ^ a) * (1 - (-X) ^ b)).coeff k = (if k = 0 then (1 : ℤ) else 0) -
     (if k = a then (-1 : ℤ) ^ a else 0) -
     (if k = b then (-1 : ℤ) ^ b else 0) +
     (if k = a + b then (-1 : ℤ) ^ (a + b) else 0) := by
 have hexp : ((1 : Polynomial ℤ) - (-X) ^ a) * (1 - (-X) ^ b) = 1 - (-X) ^ a - (-X) ^ b + (-X) ^ (a + b) := by
   rw [pow_add]
   ring
 rw [hexp]
 simp only [coeff_add,coeff_sub,coeff_one,coeff_neg_X_pow]
lemma F_poly_dvd {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (X + 1 : Polynomial ℤ) ∣ F_poly μ := by
 have hne : μ.parts ≠ 0 := by
   intro h0
   have hs := μ.parts_sum
   rw [h0,𝔡] at hs
   omega
 obtain ⟨a, t, ht⟩ := multiset_exists_cons_of_ne_zero hne
 refine ⟨geomAlt a * (t.map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod, ?_⟩
 rw [F_poly,ht,𝓔,𝓌,<- mul_assoc,mul_geomAlt]
lemma mul_P_poly {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (X + 1 : Polynomial ℤ) * P_poly μ = F_poly μ := by
 have hmod : F_poly μ %ₘ (X + 1) = 0 := (modByMonic_eq_zero_iff_dvd monic_X_add_one).mpr (F_poly_dvd hn μ)
 have h := modByMonic_add_div (F_poly μ) (X + 1)
 rw [hmod,zero_add] at h
 exact h
lemma natDegree_one_sub_neg_X_pow_le (a : ℕ) :
   ((1 : Polynomial ℤ) - (-X : Polynomial ℤ) ^ a).natDegree <= a := by
 calc ((1 : Polynomial ℤ) - (-X : Polynomial ℤ) ^ a).natDegree
     <= max (1 : Polynomial ℤ).natDegree ((-X : Polynomial ℤ) ^ a).natDegree := natDegree_sub_le _ _
   _ <= max 0 (a * (-X : Polynomial ℤ).natDegree) := max_le_max (by simp) natDegree_pow_le
   _ <= a := by simp
lemma natDegree_F_parts_le (s : Multiset ℕ) :
   ((s.map fun a => (1 : Polynomial ℤ) - (-X : Polynomial ℤ) ^ a).prod).natDegree ≤
     s.sum := by
 induction s using 𝓺 with
 | empty => simp
 | cons a t ih =>
   rw [𝓔,𝓌,𝕌]
   exact le_trans natDegree_mul_le
     (𝖛 (natDegree_one_sub_neg_X_pow_le a) ih)
lemma natDegree_P_poly_le {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (P_poly μ).natDegree <= n - 1 := by
 by_cases hP : P_poly μ = 0
 . simp [hP]
 . have hF : (F_poly μ).natDegree <= n := le_trans (natDegree_F_parts_le μ.parts) (le_of_eq μ.parts_sum)
   have hmul := mul_P_poly hn μ
   have hdeg := natDegree_mul (monic_X_add_one.ne_zero) hP
   have hdeg1 : (X + 1 : Polynomial ℤ).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
   rw [hmul,hdeg1] at hdeg
   omega
lemma eval_neg_one_P_poly_eq_sum {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (P_poly μ).eval (-1) = ∑ k ∈ 𝒞 n, (P_poly μ).coeff k * (-1 : ℤ) ^ k := by
 have hlt : (P_poly μ).natDegree < n := by
   have := natDegree_P_poly_le hn μ
   omega
 exact eval_eq_sum_range' hlt (-1)
lemma eval_neg_one_P_poly_dvd {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (n : ℤ) ∣ (P_poly μ).eval (-1) := by
 have hne : μ.parts ≠ 0 := by
   intro h0
   have hs := μ.parts_sum
   rw [h0,𝔡] at hs
   omega
 obtain ⟨a, t, ht⟩ := multiset_exists_cons_of_ne_zero hne
 by_cases ht0 : t = 0
 . subst ht0
   have ha : a = n := by
     have hs := μ.parts_sum
     rw [ht] at hs
     simpa using hs
   have hP : P_poly μ = geomAlt n := by
     rw [P_poly,F_poly,ht,ha]
     simp only [𝓔,𝕍,𝓌,𝕂, mul_one]
     rw [<- mul_geomAlt n,mul_divByMonic_cancel_left _ monic_X_add_one]
   rw [hP,eval_neg_one_geomAlt]
 . obtain ⟨b, s, hs⟩ := multiset_exists_cons_of_ne_zero ht0
   have hP : P_poly μ = (X + 1) * (geomAlt a * geomAlt b * (s.map fun c => (1 : Polynomial ℤ) - (-X : Polynomial ℤ) ^ c).prod) := by
     rw [P_poly,F_poly,ht,hs]
     simp only [𝓔,𝓌]
     have hF : (1 - (-X) ^ a) * ((1 - (-X) ^ b) * (s.map fun c => (1 : Polynomial ℤ) - (-X : Polynomial ℤ) ^ c).prod) = (X + 1) * ((X + 1) * (geomAlt a * geomAlt b * (s.map fun c => (1 : Polynomial ℤ) - (-X : Polynomial ℤ) ^ c).prod)) := by
       rw [<- mul_geomAlt a,<- mul_geomAlt b]
       ring
     rw [hF,mul_divByMonic_cancel_left _ monic_X_add_one]
   rw [hP]
   simp
lemma poly_eq_zero_of_eval_eq_zero {p : Polynomial ℚ} (hp : ∀ x : ℚ, p.eval x = 0) :
   p = 0 := by
 by_contra hne
 let s : Finset ℚ := (𝒞 (p.natDegree + 1)).image (fun k : ℕ => (k : ℚ))
 have hsub : s ⊆ p.roots.toFinset := by
   intro x hx
   exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hp x))
 have hcard1 : s.card = p.natDegree + 1 := by rw [𝒽 _ Nat.cast_injective,𝕹]
 have hcard2 : s.card <= p.roots.toFinset.card := 𝔯                   hsub
 have hcard3 : p.roots.toFinset.card <= p.roots.card := Multiset.toFinset_card_le p.roots
 have hcard4 : p.roots.card <= p.natDegree := card_roots' p
 omega
noncomputable def revPoly (d : ℕ) (f : Polynomial ℤ) : Polynomial ℤ := ∑ k ∈ 𝒞 (d + 1), C (f.coeff (d - k)) * X ^ k
lemma coeff_revPoly (d : ℕ) (f : Polynomial ℤ) (j : ℕ) :
   (revPoly d f).coeff j = if j <= d then f.coeff (d - j) else 0 := by
 simp only [revPoly,finsetSum_coeff,coeff_C_mul,coeff_X_pow, mul_ite,mul_one,mul_zero,𝓩,𝒡,Ĵ]
lemma eval_revPoly (d : ℕ) (f : Polynomial ℤ) (hf : f.natDegree <= d) {q : ℚ} (hq : q ≠ 0) :
   ((revPoly d f).map (𝒻 ℚ)).eval q = q ^ d * (f.map (𝒻 ℚ)).eval q⁻¹ := by
 have hdeg : (f.map (𝒻 ℚ)).natDegree < d + 1 := lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le hf)
 rw [eval_eq_sum_range' hdeg q⁻¹,𝓍]
 simp only [revPoly,Polynomial.map_sum,eval_finsetSum,𝔇, ĉ,𝕬,𝕎,eval_mul, eval_C,eval_pow,eval_X,coeff_map, 𝔲]
 rw [<- 𝕖 (fun k => (f.coeff (d - k) : ℚ) * q ^ k) (d + 1)]
 refine 𝒠 rfl fun m hm => ?_
 have hm' : m <= d := Ĵ.mp (𝒡.mp hm)
 have h1 : d + 1 - 1 - m = d - m := by omega
 have h2 : d - (d - m) = m := by omega
 have hqinv : q ^ m * (q⁻¹) ^ m = 1 := by rw [<- mul_pow,mul_inv_cancel₀ hq,one_pow]
 have hqsplit : q ^ d = q ^ (d - m) * q ^ m := by rw [<- pow_add,𝓮                  hm']
 rw [h1,h2,hqsplit]
 linear_combination -((f.coeff m : ℚ) * q ^ (d - m)) * hqinv
lemma eval_F_parts_inv (s : Multiset ℕ) {q : ℚ} (hq : q ≠ 0) :
   q ^ s.sum * ((s.map fun a => (1 : Polynomial ℤ) - (-X) ^ a).prod.map
     (𝒻 ℚ)).eval q⁻¹ =
   (-1 : ℚ) ^ (s.sum + s.card) * ((s.map fun a => (1 : Polynomial ℤ) - (-X) ^ a).prod.map
       (𝒻 ℚ)).eval q := by
 induction s using 𝓺 with
 | empty => simp
 | cons a t ih =>
   simp only [𝕌,Ċ,𝓔,𝓌, 𝔇,eval_mul]
   set A₁ := (((1 : Polynomial ℤ) - (-X) ^ a).map (𝒻 ℚ)).eval q⁻¹
   set A₂ := (((1 : Polynomial ℤ) - (-X) ^ a).map (𝒻 ℚ)).eval q
   set B₁ := ((t.map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod.map
     (𝒻 ℚ)).eval q⁻¹
   set B₂ := ((t.map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod.map
     (𝒻 ℚ)).eval q
   have hstep : q ^ a * A₁ = (-1 : ℚ) ^ (a + 1) * A₂ := by
     simp only [A₁,A₂,𝖝,𝕭,𝕬, Polynomial.map_neg,𝕎,eval_sub,eval_one, eval_pow,eval_neg,eval_X]
     have hqinv : q ^ a * (q⁻¹) ^ a = 1 := by rw [<- mul_pow,mul_inv_cancel₀ hq,one_pow]
     have hneg : (-1 : ℚ) ^ a * (-1 : ℚ) ^ a = 1 := neg_one_pow_mul_self a
     rw [neg_eq_neg_one_mul q⁻¹,mul_pow,neg_eq_neg_one_mul q,mul_pow,pow_succ]
     linear_combination -((-1 : ℚ) ^ a) * hqinv - q ^ a * hneg
   calc q ^ (a + t.sum) * (A₁ * B₁)
       = (q ^ a * A₁) * (q ^ t.sum * B₁) := by rw [pow_add]; ring
     _ = ((-1 : ℚ) ^ (a + 1) * A₂) * ((-1 : ℚ) ^ (t.sum + t.card) * B₂) := by rw [hstep,ih]
     _ = (-1 : ℚ) ^ (a + t.sum + (t.card + 1)) * (A₂ * B₂) := by
       have hexp : a + t.sum + (t.card + 1) = (a + 1) + (t.sum + t.card) := by omega
       rw [hexp,pow_add]
       ring
lemma coeff_P_poly_symm {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) {j : ℕ} (hj : j < n) :
   (P_poly μ).coeff (n - 1 - j) = (-1 : ℤ) ^ (n + μ.parts.card) * (P_poly μ).coeff j := by
 let i := 𝒻 ℚ
 let D : Polynomial ℤ := revPoly (n - 1) (P_poly μ) - C ((-1 : ℤ) ^ (n + μ.parts.card)) * P_poly μ
 have hDeval : ∀ q : ℚ, ((D.map i) * (X + 1) * X).eval q = 0 := by
   intro q
   by_cases hq : q = 0
   . simp [hq]
   . simp only [eval_mul,eval_add,eval_X,eval_one]
     have hmulP : ((X + 1 : Polynomial ℤ) * P_poly μ).map i = (F_poly μ).map i :=
       congr_arg (map i) (mul_P_poly hn μ)
     have hFq : (q + 1) * ((P_poly μ).map i).eval q = ((F_poly μ).map i).eval q := by
       have h := congr_arg (eval q) hmulP
       simpa [𝔇,𝖞,𝕎,𝕭] using h
     have hFqinv : (q⁻¹ + 1) * ((P_poly μ).map i).eval q⁻¹ = ((F_poly μ).map i).eval q⁻¹ := by
       have h := congr_arg (eval q⁻¹) hmulP
       simpa [𝔇,𝖞,𝕎,𝕭] using h
     have hrev := eval_revPoly (n - 1) (P_poly μ) (natDegree_P_poly_le hn μ) hq
     have hFinv := eval_F_parts_inv μ.parts hq
     rw [μ.parts_sum] at hFinv
     change q ^ n * ((F_poly μ).map i).eval q⁻¹ = (-1 : ℚ) ^ (n + μ.parts.card) * ((F_poly μ).map i).eval q at hFinv
     have hqpow : q ^ (n - 1) * (q + 1) = q ^ n * (q⁻¹ + 1) := by
       have hqn : q ^ n = q ^ (n - 1) * q := by
         conv_lhs => rw [<- 𝓮 hn]
         rw [pow_add,pow_one]
       rw [hqn,mul_assoc]
       congr 1
       rw [mul_add,mul_inv_cancel₀ hq,mul_one,add_comm]
     have hDmul : (D.map i).eval q * (q + 1) = 0 := by
       simp only [D,𝖝,𝔇,ĉ,eval_sub, eval_mul,eval_C]
       simp only [i,𝔲,𝖁,𝖂,𝔹]
       rw [hrev,sub_mul]
       have ht1 : q ^ (n - 1) * ((P_poly μ).map (𝒻 ℚ)).eval q⁻¹ * (q + 1) = q ^ n * ((F_poly μ).map (𝒻 ℚ)).eval q⁻¹ := by
         calc q ^ (n - 1) * ((P_poly μ).map (𝒻 ℚ)).eval q⁻¹ * (q + 1)
             = (q ^ (n - 1) * (q + 1)) * ((P_poly μ).map (𝒻 ℚ)).eval q⁻¹ := by ring
           _ = q ^ n * ((q⁻¹ + 1) * ((P_poly μ).map (𝒻 ℚ)).eval q⁻¹) := by rw [hqpow]; ring
           _ = q ^ n * ((F_poly μ).map (𝒻 ℚ)).eval q⁻¹ := by rw [hFqinv]
       have ht2 : (-1 : ℚ) ^ (n + μ.parts.card) * ((P_poly μ).map (𝒻               ℚ)).eval q * (q + 1) = (-1 : ℚ) ^ (n + μ.parts.card) * ((F_poly μ).map (𝒻               ℚ)).eval q := by
         calc (-1 : ℚ) ^ (n + μ.parts.card) * ((P_poly μ).map (𝒻               ℚ)).eval q * (q + 1)
             = (-1 : ℚ) ^ (n + μ.parts.card) * ((q + 1) * ((P_poly μ).map (𝒻 ℚ)).eval q) := by ring
           _ = (-1 : ℚ) ^ (n + μ.parts.card) * ((F_poly μ).map (𝒻               ℚ)).eval q := by rw [hFq]
       rw [ht1,ht2,hFinv,sub_self]
     rw [hDmul,zero_mul]
 have hprod0 : (D.map i) * (X + 1) * X = 0 := poly_eq_zero_of_eval_eq_zero hDeval
 have hXne : (X : Polynomial ℚ) ≠ 0 := X_ne_zero
 have hX1ne : (X + 1 : Polynomial ℚ) ≠ 0 := (monic_X_add_C 1).ne_zero
 have hDmap0 : D.map i = 0 := by
   rcases mul_eq_zero.mp hprod0 with h1 | h2
   . rcases mul_eq_zero.mp h1 with h3 | h4
     . exact h3
     . exact absurd h4 hX1ne
   . exact absurd h2 hXne
 have hD0 : D = 0 := by
   apply Polynomial.map_injective i Ĥ
   rw [hDmap0,Polynomial.map_zero]
 have heq : revPoly (n - 1) (P_poly μ) = C ((-1 : ℤ) ^ (n + μ.parts.card)) * P_poly μ := sub_eq_zero.mp hD0
 have hcoeff := congr_arg (fun p : Polynomial ℤ => p.coeff j) heq
 rw [coeff_revPoly,if_pos (by omega : j <= n - 1),coeff_C_mul] at hcoeff
 exact hcoeff
def part1 (n : ℕ) (hn : 0 < n) : 𝒢 n :=
 { parts := n ::ₘ 0
   parts_pos := by
     intro i hi
     simp only [𝔢,𝕠,or_false] at hi
     omega
   parts_sum := by simp }
def part2 {n : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = n) :
   𝒢 n :=
 { parts := a ::ₘ b ::ₘ 0
   parts_pos := by
     intro i hi
     simp only [𝔢,𝕠,or_false] at hi
     rcases hi with rfl | rfl <;> assumption
   parts_sum := by simp [hab] }
def part3_one {n : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : 1 + a + b = n) :
   𝒢 n :=
 { parts := 1 ::ₘ a ::ₘ b ::ₘ 0
   parts_pos := by
     intro i hi
     simp only [𝔢,𝕠,or_false] at hi
     rcases hi with rfl | rfl | rfl
     . omega
     . exact ha
     . exact hb
   parts_sum := by simp [<- add_assoc,hab] }
lemma P_poly_part1 (n : ℕ) (hn : 0 < n) : P_poly (part1 n hn) = geomAlt n := by
 rw [P_poly,F_poly,part1]
 simp only [𝓔,𝕍,𝓌,𝕂,mul_one]
 rw [<- mul_geomAlt n,mul_divByMonic_cancel_left _ monic_X_add_one]
lemma P_poly_part2 {n : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = n) :
   P_poly (part2 a b ha hb hab) = geomAlt a * (1 - (-X : Polynomial ℤ) ^ b) := by
 rw [P_poly,F_poly,part2]
 simp only [𝓔,𝕍,𝓌,𝕂,mul_one]
 rw [<- mul_geomAlt a,mul_assoc,mul_divByMonic_cancel_left _ monic_X_add_one]
lemma P_poly_part3_one {n : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
   (hab : 1 + a + b = n) :
   P_poly (part3_one a b ha hb hab) = (1 - (-X : Polynomial ℤ) ^ a) * (1 - (-X : Polynomial ℤ) ^ b) := by
 rw [P_poly,F_poly,part3_one]
 simp only [𝓔,𝕍,𝓌,𝕂,mul_one]
 have h1 : (1 : Polynomial ℤ) - (-X) ^ 1 = X + 1 := by rw [pow_one,sub_neg_eq_add,add_comm]
 rw [h1,mul_divByMonic_cancel_left _ monic_X_add_one]
def inRowSpan {n : ℕ} (w : Fin n -> ℤ) : Prop := ∃ c : 𝒢             n -> ℤ, ∀ k : Fin n, ∑ μ : 𝒢             n, c μ * H_mat n μ k = w k
lemma inRowSpan_partition {n : ℕ} (μ : 𝒢 n) :
   inRowSpan (fun k : Fin n => (P_poly μ).coeff k.val) := by
 classical
 refine ⟨fun ν => if ν = μ then 1 else 0, fun k => ?_⟩
 simp [H_mat]
lemma inRowSpan_zero {n : ℕ} : inRowSpan (fun _ : Fin n => (0 : ℤ)) := ⟨fun _ => 0, fun _ => by simp⟩
lemma inRowSpan_add {n : ℕ} {u v : Fin n -> ℤ}
   (hu : inRowSpan u) (hv : inRowSpan v) : inRowSpan (fun k => u k + v k) := by
 rcases hu with ⟨c₁, hc₁⟩
 rcases hv with ⟨c₂, hc₂⟩
 refine ⟨fun μ => c₁ μ + c₂ μ, fun k => ?_⟩
 simp only [add_mul,𝓐,hc₁ k,hc₂ k]
lemma inRowSpan_sub {n : ℕ} {u v : Fin n -> ℤ}
   (hu : inRowSpan u) (hv : inRowSpan v) : inRowSpan (fun k => u k - v k) := by
 rcases hu with ⟨c₁, hc₁⟩
 rcases hv with ⟨c₂, hc₂⟩
 refine ⟨fun μ => c₁ μ - c₂ μ, fun k => ?_⟩
 simp only [sub_mul,𝒹,hc₁ k,hc₂ k]
lemma inRowSpan_smul {n : ℕ} (z : ℤ) {u : Fin n -> ℤ} (hu : inRowSpan u) :
   inRowSpan (fun k => z * u k) := by
 rcases hu with ⟨c, hc⟩
 refine ⟨fun μ => z * c μ, fun k => ?_⟩
 simp only [mul_assoc,<- 𝓍,hc k]
lemma inRowSpan_congr {n : ℕ} {u v : Fin n -> ℤ} (h : ∀ k, u k = v k)
   (hu : inRowSpan u) : inRowSpan v := by
 rcases hu with ⟨c, hc⟩
 exact ⟨c, fun k => (hc k).trans (h k)⟩
lemma inRowSpan_sum {n : ℕ} {ι : Type*} (s : Finset ι) (w : ι -> Fin n -> ℤ)
   (hw : ∀ i ∈ s, inRowSpan (w i)) : inRowSpan (fun k => ∑ i ∈ s, w i k) := by
 classical
 induction s using 𝔮 with
 | empty => simpa using inRowSpan_zero (n := n)
 | insert a t ha ih =>
   have h1 := hw a (𝓂 a t)
   have h2 := ih fun i hi => hw i (𝓜 hi)
   exact inRowSpan_congr (fun k => by simp [𝕒 ha]) (inRowSpan_add h1 h2)
lemma exists_matrix_of_inRowSpan {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
   (h : ∀ r : Fin n, inRowSpan (fun k => B r k)) :
   ∃ R : Matrix (Fin n) (𝒢 n) ℤ, R * H_mat n = B := by
 classical
 refine ⟨𝒿 fun r μ => Classical.choose (h r) μ, ?_⟩
 ext r k
 simpa [𝒨] using Classical.choose_spec (h r) k
lemma B₁_odd_row0 (m : ℕ) (k : Fin (2 * m + 1)) :
   B₁_odd m ⟨0, by omega⟩ k = if k.val = m then (2 * m + 1 : ℤ) else 0 := by
 simp [B₁_odd]
lemma B₁_odd_rowA (m j : ℕ) (hj : j < m) (k : Fin (2 * m + 1)) :
   B₁_odd m ⟨j + 1, by omega⟩ k = (if k.val = j then (1 : ℤ) else 0) - (if k.val = 2 * m - j then 1 else 0) := by
 simp only [B₁_odd,𝒤]
 rw [if_neg (by omega),if_pos (by omega)]
 have hsub : j + 1 - 1 = j := by omega
 simp [hsub]
lemma B₁_odd_rowD (m j : ℕ) (hj : j < m) (k : Fin (2 * m + 1)) :
   B₁_odd m ⟨m + 1 + j, by omega⟩ k = (if k.val = j then (2 : ℤ) else 0) -
     (if k.val = m then 2 * (-1 : ℤ) ^ (j + m) else 0) := by
 simp only [B₁_odd,𝒤]
 rw [if_neg (by omega),if_neg (by omega)]
 simp
lemma B₁_odd_det_ne_zero (m : ℕ) : (B₁_odd m).det ≠ 0 := by
 let W : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ := 𝒿 fun i r =>
     if r.val = 0 then
       ((-1 : ℚ) ^ (m + i.val)) / (2 * (m : ℚ) + 1)
     else if r.val <= m then
       let j := r.val - 1;
       -(if 2 * m - j = i.val then (1 : ℚ) else 0)
     else
       let j := r.val - 1 - m;
       ((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2
 have hWB : W * (B₁_odd m).map (𝒻 ℚ) = 1 := by
   ext i k
   simp only [𝒨,𝓥,𝔲,𝓑]
   rw [sum_fin_odd m]
   have h0 : W i ⟨0, by omega⟩ * (B₁_odd m ⟨0, by omega⟩ k : ℚ) =
       if k.val = m then (-1 : ℚ) ^ (m + i.val) else 0 := by
     rw [B₁_odd_row0]
     simp only [W,𝒤,↓reduceIte]
     split_ifs with hkm
     . push_cast
       exact div_mul_cancel₀ _ (by positivity)
     . simp
   have hA : ∑ j : Fin m, W i ⟨j.val + 1, by have := j.isLt; omega⟩ * (B₁_odd m ⟨j.val + 1, by have := j.isLt; omega⟩ k : ℚ) = ∑ j ∈ 𝒞 m, (-(if 2 * m - j = i.val then (1 : ℚ) else 0)) * ((if k.val = j then (1 : ℚ) else 0) - (if k.val = 2 * m - j then 1 else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < m := j.isLt
     rw [B₁_odd_rowA m j.val hj']
     simp only [W,𝒤]
     rw [if_neg (by omega),if_pos (by omega)]
     simp
   have hD : ∑ j : Fin m, W i ⟨m + 1 + j.val, by have := j.isLt; omega⟩ * (B₁_odd m ⟨m + 1 + j.val, by have := j.isLt; omega⟩ k : ℚ) = ∑ j ∈ 𝒞 m, (((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2) * ((if k.val = j then (2 : ℚ) else 0) -
             (if k.val = m then 2 * (-1 : ℚ) ^ (j + m) else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < m := j.isLt
     rw [B₁_odd_rowD m j.val hj']
     simp only [W,𝒤]
     rw [if_neg (by omega),if_neg (by omega)]
     simp
   rw [h0,hA,hD]
   by_cases hkm : k.val < m
   . rw [if_neg (by omega : k.val ≠ m),zero_add]
     have hA1 : ∑ j ∈ 𝒞 m, (-(if 2 * m - j = i.val then (1 : ℚ) else 0)) * ((if k.val = j then (1 : ℚ) else 0) - (if k.val = 2 * m - j then 1 else 0)) = -(if 2 * m - k.val = i.val then (1 : ℚ) else 0) := by
       have hcongr : ∀ j ∈ 𝒞 m, (-(if 2 * m - j = i.val then (1 : ℚ) else 0)) * ((if k.val = j then (1 : ℚ) else 0) - (if k.val = 2 * m - j then 1 else 0)) =
           if k.val = j then -(if 2 * m - j = i.val then (1 : ℚ) else 0) else 0 := by
         intro j hj
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ 2 * m - j)]
         split_ifs <;> ring
       rw [𝒠 rfl hcongr,𝓩,if_pos (𝒡.mpr hkm)]
     have hD1 : ∑ j ∈ 𝒞 m, (((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2) * ((if k.val = j then (2 : ℚ) else 0) -
             (if k.val = m then 2 * (-1 : ℚ) ^ (j + m) else 0)) =
         (if k.val = i.val then (1 : ℚ) else 0) + (if 2 * m - k.val = i.val then (1 : ℚ) else 0) := by
       have hcongr : ∀ j ∈ 𝒞 m, (((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2) * ((if k.val = j then (2 : ℚ) else 0) -
               (if k.val = m then 2 * (-1 : ℚ) ^ (j + m) else 0)) =
           if k.val = j then
             (if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)
           else 0 := by
         intro j _
         rw [if_neg (by omega : k.val ≠ m)]
         split_ifs <;> ring
       rw [𝒠 rfl hcongr,𝓩,if_pos (𝒡.mpr hkm)]
     rw [hA1,hD1]
     have hcancel : -(if 2 * m - k.val = i.val then (1 : ℚ) else 0) + ((if k.val = i.val then (1 : ℚ) else 0) + (if 2 * m - k.val = i.val then (1 : ℚ) else 0)) =
         if k.val = i.val then (1 : ℚ) else 0 := by ring
     rw [hcancel]
     by_cases hki : k.val = i.val
     . rw [if_pos hki,if_pos (Fin.ext hki.symm)]
     . rw [if_neg hki,if_neg (fun h => hki (by subst h; rfl))]
   . by_cases hkeq : k.val = m
     . rw [if_pos hkeq]
       have hA0 : ∑ j ∈ 𝒞 m, (-(if 2 * m - j = i.val then (1 : ℚ) else 0)) * ((if k.val = j then (1 : ℚ) else 0) - (if k.val = 2 * m - j then 1 else 0)) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (show k.val ≠ j by omega),if_neg (show k.val ≠ 2 * m - j by omega)]
         ring
       have hD1 : ∑ j ∈ 𝒞 m, (((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2) * ((if k.val = j then (2 : ℚ) else 0) -
               (if k.val = m then 2 * (-1 : ℚ) ^ (j + m) else 0)) =
           -(∑ j ∈ 𝒞 m, (if j = i.val then (-1 : ℚ) ^ (j + m) else 0)) -
           (∑ j ∈ 𝒞 m, (if 2 * m - j = i.val then (-1 : ℚ) ^ (j + m) else 0)) := by
         have hcongr : ∀ j ∈ 𝒞 m, (((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2) * ((if k.val = j then (2 : ℚ) else 0) -
                 (if k.val = m then 2 * (-1 : ℚ) ^ (j + m) else 0)) =
             -(if j = i.val then (-1 : ℚ) ^ (j + m) else 0) -
               (if 2 * m - j = i.val then (-1 : ℚ) ^ (j + m) else 0) := by
           intro j hj
           have hj' : j < m := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ j),if_pos hkeq]
           split_ifs <;> ring
         rw [𝒠 rfl hcongr,𝒹,𝔚]
       rw [hA0,add_zero,hD1,𝓎]
       by_cases him : i.val < m
       . have h2 : ∑ j ∈ 𝒞 m, (if 2 * m - j = i.val then (-1 : ℚ) ^ (j + m) else 0) = 0 := by
           refine 𝒬 fun j hj => ?_
           have hj' : j < m := 𝒡.mp hj
           rw [if_neg (by omega)]
         rw [if_pos (𝒡.mpr him),h2,if_neg (fun h => by subst h; omega)]
         rw [add_comm i.val m]
         ring
       . by_cases hieq : i.val = m
         . have h2 : ∑ j ∈ 𝒞 m, (if 2 * m - j = i.val then (-1 : ℚ) ^ (j + m) else 0) = 0 := by
             refine 𝒬 fun j hj => ?_
             have hj' : j < m := 𝒡.mp hj
             rw [if_neg (by omega)]
           rw [if_neg (by rw [𝒡]; omega),h2,if_pos (Fin.ext (by omega))]
           rw [hieq,<- two_mul,pow_mul]
           norm_num
         . have h2 : ∑ j ∈ 𝒞 m, (if 2 * m - j = i.val then (-1 : ℚ) ^ (j + m) else 0) = (-1 : ℚ) ^ ((2 * m - i.val) + m) := by
             have hi_lt : i.val < 2 * m + 1 := i.isLt
             have hcongr : ∀ j ∈ 𝒞 m, (if 2 * m - j = i.val then (-1 : ℚ) ^ (j + m) else 0) =
                 if j = 2 * m - i.val then (-1 : ℚ) ^ (j + m) else 0 := by
               intro j hj
               have hj' : j < m := 𝒡.mp hj
               by_cases hji : 2 * m - j = i.val
               . rw [if_pos hji,if_pos (show j = 2 * m - i.val by omega)]
               . rw [if_neg hji,if_neg (show j ≠ 2 * m - i.val by omega)]
             rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
           rw [if_neg (by rw [𝒡]; omega),h2,if_neg (fun h => by subst h; omega)]
           have hsign : (-1 : ℚ) ^ ((2 * m - i.val) + m) = (-1 : ℚ) ^ (m + i.val) := by
             have hi_le : i.val <= 2 * m := by omega
             rw [pow_add,pow_add, neg_one_pow_sub_of_even hi_le ⟨m,by omega⟩,mul_comm]
           rw [hsign]
           ring
     . have hk_gt : m < k.val := by omega
       have hk_lt : k.val < 2 * m + 1 := k.isLt
       rw [if_neg (by omega : k.val ≠ m),zero_add]
       have hD0 : ∑ j ∈ 𝒞 m, (((if j = i.val then (1 : ℚ) else 0) + (if 2 * m - j = i.val then (1 : ℚ) else 0)) / 2) * ((if k.val = j then (2 : ℚ) else 0) -
               (if k.val = m then 2 * (-1 : ℚ) ^ (j + m) else 0)) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ j),if_neg (by omega : k.val ≠ m)]
         ring
       have hA1 : ∑ j ∈ 𝒞 m, (-(if 2 * m - j = i.val then (1 : ℚ) else 0)) * ((if k.val = j then (1 : ℚ) else 0) - (if k.val = 2 * m - j then 1 else 0)) =
           if k.val = i.val then (1 : ℚ) else 0 := by
         have hcongr : ∀ j ∈ 𝒞 m, (-(if 2 * m - j = i.val then (1 : ℚ) else 0)) * ((if k.val = j then (1 : ℚ) else 0) - (if k.val = 2 * m - j then 1 else 0)) =
             if j = 2 * m - k.val then (if 2 * m - j = i.val then (1 : ℚ) else 0) else 0 := by
           intro j hj
           have hj' : j < m := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ j)]
           by_cases hkj : k.val = 2 * m - j
           . rw [if_pos hkj,if_pos (show j = 2 * m - k.val by omega)]; ring
           . rw [if_neg hkj,if_neg (show j ≠ 2 * m - k.val by omega)]; ring
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : 2 * m - (2 * m - k.val) = k.val := by omega
         rw [hsub]
       rw [hA1,hD0,add_zero]
       by_cases hki : k.val = i.val
       . rw [if_pos hki,if_pos (Fin.ext hki.symm)]
       . rw [if_neg hki,if_neg (fun h => hki (by subst h; rfl))]
 have hdetQ : ((B₁_odd m).map (𝒻 ℚ)).det ≠ 0 := by
   intro h0
   have h1 := congr_arg ĺ hWB
   rw [𝒶,h0,mul_zero,𝓠] at h1
   exact zero_ne_one h1
 intro h0
 apply hdetQ
 change ((𝒻 ℚ).mapMatrix (B₁_odd m)).det = 0
 rw [<- RingHom.map_det,h0,map_zero]
theorem exists_H_basis_odd (m : ℕ) (hm : 1 <= m) :
   ∃ (R₁ : Matrix (Fin (2 * m + 1)) (𝒢 (2 * m + 1)) ℤ)
     (L₁ : Matrix (𝒢 (2 * m + 1)) (Fin (2 * m + 1)) ℤ),
     R₁ * H_mat (2 * m + 1) = B₁_odd m ∧
     L₁ * B₁_odd m = H_mat (2 * m + 1) ∧
     (B₁_odd m).det ≠ 0 := by
 have hn1 : 1 <= 2 * m + 1 := by omega
 let L₁ : Matrix (𝒢             (2 * m + 1)) (Fin (2 * m + 1)) ℤ := 𝒿         fun μ r =>
     if r.val = 0 then
       ((-1 : ℤ) ^ m * (P_poly μ).eval (-1)) / (2 * m + 1 : ℤ)
     else if r.val <= m then
       let j := r.val - 1;
       -(P_poly μ).coeff (2 * m - j)
     else
       let j := r.val - 1 - m;
       ((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) / 2
 have hL₁ : L₁ * B₁_odd m = H_mat (2 * m + 1) := by
   ext μ k
   simp only [𝒨,H_mat,𝒤]
   rw [sum_fin_odd m]
   have hsymm : ∀ j < m, (2 : ℤ) ∣ ((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) := by
     intro j hj
     have hs := coeff_P_poly_symm hn1 μ (show j < 2 * m + 1 by omega)
     have hsub : 2 * m + 1 - 1 - j = 2 * m - j := by omega
     rw [hsub] at hs
     rw [hs]
     have hfac : (P_poly μ).coeff j + (-1 : ℤ) ^ (2 * m + 1 + μ.parts.card) * (P_poly μ).coeff j = (1 + (-1 : ℤ) ^ (2 * m + 1 + μ.parts.card)) * (P_poly μ).coeff j := by ring
     rw [hfac]
     exact dvd_mul_of_dvd_left (two_dvd_one_add_neg_one_pow _) _
   have hdvd0 : (2 * m + 1 : ℤ) ∣ ((-1 : ℤ) ^ m * (P_poly μ).eval (-1)) := by
     have h := eval_neg_one_P_poly_dvd hn1 μ
     have hcast : ((2 * m + 1 : ℕ) : ℤ) = (2 * m + 1 : ℤ) := by push_cast; rfl
     rw [hcast] at h
     exact dvd_mul_of_dvd_right h _
   have h0 : L₁ μ ⟨0, by omega⟩ * B₁_odd m ⟨0, by omega⟩ k =
       if k.val = m then (-1 : ℤ) ^ m * (P_poly μ).eval (-1) else 0 := by
     rw [B₁_odd_row0]
     simp only [L₁,𝒤,↓reduceIte]
     split_ifs with hkm
     . exact 𝓪 hdvd0
     . simp
   have hA : ∑ j : Fin m, L₁ μ ⟨j.val + 1, by have := j.isLt; omega⟩ * B₁_odd m ⟨j.val + 1, by have := j.isLt; omega⟩ k = ∑ j ∈ 𝒞 m, (-(P_poly μ).coeff (2 * m - j)) * ((if k.val = j then (1 : ℤ) else 0) - (if k.val = 2 * m - j then 1 else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < m := j.isLt
     rw [B₁_odd_rowA m j.val hj']
     simp only [L₁,𝒤]
     rw [if_neg (by omega),if_pos (by omega)]
     simp
   have hD : ∑ j : Fin m, L₁ μ ⟨m + 1 + j.val, by have := j.isLt; omega⟩ * B₁_odd m ⟨m + 1 + j.val, by have := j.isLt; omega⟩ k = ∑ j ∈ 𝒞 m, (((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) / 2) * ((if k.val = j then (2 : ℤ) else 0) -
             (if k.val = m then 2 * (-1 : ℤ) ^ (j + m) else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < m := j.isLt
     rw [B₁_odd_rowD m j.val hj']
     simp only [L₁,𝒤]
     rw [if_neg (by omega),if_neg (by omega)]
     simp
   rw [h0,hA,hD]
   by_cases hkm : k.val < m
   . rw [if_neg (by omega : k.val ≠ m),zero_add]
     have hA1 : ∑ j ∈ 𝒞 m, (-(P_poly μ).coeff (2 * m - j)) * ((if k.val = j then (1 : ℤ) else 0) - (if k.val = 2 * m - j then 1 else 0)) = -(P_poly μ).coeff (2 * m - k.val) := by
       have hcongr : ∀ j ∈ 𝒞 m, (-(P_poly μ).coeff (2 * m - j)) * ((if k.val = j then (1 : ℤ) else 0) - (if k.val = 2 * m - j then 1 else 0)) =
           if k.val = j then -(P_poly μ).coeff (2 * m - j) else 0 := by
         intro j hj
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ 2 * m - j)]
         split_ifs <;> ring
       rw [𝒠 rfl hcongr,𝓩,if_pos (𝒡.mpr hkm)]
     have hD1 : ∑ j ∈ 𝒞 m, (((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) / 2) * ((if k.val = j then (2 : ℤ) else 0) -
             (if k.val = m then 2 * (-1 : ℤ) ^ (j + m) else 0)) =
         (P_poly μ).coeff k.val + (P_poly μ).coeff (2 * m - k.val) := by
       have hcongr : ∀ j ∈ 𝒞 m, (((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) / 2) * ((if k.val = j then (2 : ℤ) else 0) -
               (if k.val = m then 2 * (-1 : ℤ) ^ (j + m) else 0)) =
           if k.val = j then (P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j) else 0 := by
         intro j hj
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ m),sub_zero]
         split_ifs with hkj
         . exact 𝓪 (hsymm j hj')
         . simp
       rw [𝒠 rfl hcongr,𝓩,if_pos (𝒡.mpr hkm)]
     rw [hA1,hD1]
     ring
   . by_cases hkeq : k.val = m
     . rw [if_pos hkeq,hkeq]
       have hA0 : ∑ j ∈ 𝒞 m, (-(P_poly μ).coeff (2 * m - j)) * ((if m = j then (1 : ℤ) else 0) - (if m = 2 * m - j then 1 else 0)) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega),if_neg (by omega)]
         ring
       have hD1 : ∑ j ∈ 𝒞 m, (((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) / 2) * ((if m = j then (2 : ℤ) else 0) -
               (if m = m then 2 * (-1 : ℤ) ^ (j + m) else 0)) =
           -(∑ j ∈ 𝒞 m, ((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) * (-1 : ℤ) ^ (j + m)) := by
         rw [<- 𝔚]
         refine 𝒠 rfl fun j hj => ?_
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega : m ≠ j),if_pos rfl,zero_sub,mul_neg,<- mul_assoc, 𝓪 (hsymm j hj')]
       rw [hA0,add_zero,hD1]
       have heval : (-1 : ℤ) ^ m * (P_poly μ).eval (-1) = (P_poly μ).coeff m + ∑ j ∈ 𝒞 m, ((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) * (-1 : ℤ) ^ (j + m) := by
         rw [eval_neg_one_P_poly_eq_sum hn1 μ,sum_range_odd m,mul_add,𝓍]
         congr 1
         . calc (-1 : ℤ) ^ m * ((P_poly μ).coeff m * (-1 : ℤ) ^ m)
               = (P_poly μ).coeff m * ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) := by ring
             _ = (P_poly μ).coeff m := by rw [neg_one_pow_mul_self,mul_one]
         . refine 𝒠 rfl fun j hj => ?_
           have hj' : j < m := 𝒡.mp                hj
           have hsign : (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := neg_one_pow_sub_of_even (by omega) ⟨m, by omega⟩
           rw [hsign,pow_add]
           ring
       rw [heval]
       ring
     . have hk_gt : m < k.val := by omega
       have hk_lt : k.val < 2 * m + 1 := k.isLt
       rw [if_neg (by omega : k.val ≠ m),zero_add]
       have hD0 : ∑ j ∈ 𝒞 m, (((P_poly μ).coeff j + (P_poly μ).coeff (2 * m - j)) / 2) * ((if k.val = j then (2 : ℤ) else 0) -
               (if k.val = m then 2 * (-1 : ℤ) ^ (j + m) else 0)) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ j),if_neg (by omega : k.val ≠ m)]
         ring
       have hA1 : ∑ j ∈ 𝒞 m, (-(P_poly μ).coeff (2 * m - j)) * ((if k.val = j then (1 : ℤ) else 0) - (if k.val = 2 * m - j then 1 else 0)) = (P_poly μ).coeff k.val := by
         have hcongr : ∀ j ∈ 𝒞 m, (-(P_poly μ).coeff (2 * m - j)) * ((if k.val = j then (1 : ℤ) else 0) - (if k.val = 2 * m - j then 1 else 0)) =
             if j = 2 * m - k.val then (P_poly μ).coeff (2 * m - j) else 0 := by
           intro j hj
           have hj' : j < m := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ j)]
           by_cases hkj : k.val = 2 * m - j
           . rw [if_pos hkj,if_pos (show j = 2 * m - k.val by omega)]; ring
           . rw [if_neg hkj,if_neg (show j ≠ 2 * m - k.val by omega)]; ring
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : 2 * m - (2 * m - k.val) = k.val := by omega
         rw [hsub]
       rw [hA1,hD0,add_zero]
 have hrowA : ∀ j : ℕ, (hj : j < m) →
     inRowSpan (fun k : Fin (2 * m + 1) => B₁_odd m ⟨j + 1, by omega⟩ k) := by
   intro j hj
   by_cases hj0 : j = 0
   . subst hj0
     let μ₂ := part2 1 (2 * m) (by omega) (by omega) (by omega : 1 + 2 * m = 2 * m + 1)
     refine inRowSpan_congr (fun k => ?_) (inRowSpan_partition μ₂)
     rw [B₁_odd_rowA m 0 hj,P_poly_part2,coeff_geomAlt_mul_one_sub]
     have hk_lt : k.val < 2 * m + 1 := k.isLt
     have heven : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
     by_cases hk0 : k.val = 0
     . simp [hk0,show ¬(2 * m <= 0) by omega,show m ≠ 0 by omega]
     . by_cases hkt : k.val = 2 * m
       . simp [hkt,show ¬(2 * m < 1) by omega,heven,show m ≠ 0 by omega]
       . simp [hk0,hkt,show ¬(k.val < 1) by omega, show ¬(2 * m <= k.val /\ k.val < 1 + 2 * m) by omega]
   . let μ₂a := part2 (j + 1) (2 * m - j) (by omega) (by omega)
       (by omega : j + 1 + (2 * m - j) = 2 * m + 1)
     let μ₂b := part2 j (2 * m + 1 - j) (by omega) (by omega)
       (by omega : j + (2 * m + 1 - j) = 2 * m + 1)
     refine inRowSpan_congr (fun k => ?_)
       (inRowSpan_smul ((-1 : ℤ) ^ j)
         (inRowSpan_sub (inRowSpan_partition μ₂a) (inRowSpan_partition μ₂b)))
     rw [B₁_odd_rowA m j hj,P_poly_part2,P_poly_part2, coeff_geomAlt_mul_one_sub,coeff_geomAlt_mul_one_sub]
     have hk_lt : k.val < 2 * m + 1 := k.isLt
     have hdiff1 : (if k.val < j + 1 then (-1 : ℤ) ^ k.val else 0) -
         (if k.val < j then (-1 : ℤ) ^ k.val else 0) =
         if k.val = j then (-1 : ℤ) ^ j else 0 := by
       by_cases hkj : k.val = j
       . simp [hkj]
       . by_cases hlt : k.val < j
         . simp [hkj,hlt,show k.val < j + 1 by omega]
         . simp [hkj,hlt,show ¬(k.val < j + 1) by omega]
     have hdiff2 :
         (if 2 * m - j <= k.val /\ k.val < j + 1 + (2 * m - j) then (-1 : ℤ) ^ k.val else 0) -
         (if 2 * m + 1 - j <= k.val /\ k.val < j + (2 * m + 1 - j) then (-1 : ℤ) ^ k.val else 0) =
         if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0 := by
       have hsign : (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := neg_one_pow_sub_of_even (by omega) ⟨m, by omega⟩
       by_cases hk2 : k.val = 2 * m - j
       . simp [hk2,show ¬(2 * m + 1 - j <= 2 * m - j) by omega, show 2 * m - j < j + 1 + (2 * m - j) by omega,hsign]
       . by_cases hge : 2 * m + 1 - j <= k.val
         . simp [hk2,hge,show 2 * m - j <= k.val by omega, show k.val < j + 1 + (2 * m - j) by omega, show k.val < j + (2 * m + 1 - j) by omega]
         . simp [hk2,hge,show ¬(2 * m - j <= k.val) by omega]
     have hsub : ((if k.val < j + 1 then (-1 : ℤ) ^ k.val else 0) -
           (if 2 * m - j <= k.val /\ k.val < j + 1 + (2 * m - j) then (-1 : ℤ) ^ k.val else 0)) -
         ((if k.val < j then (-1 : ℤ) ^ k.val else 0) -
           (if 2 * m + 1 - j <= k.val /\ k.val < j + (2 * m + 1 - j) then (-1 : ℤ) ^ k.val else 0)) =
         (if k.val = j then (-1 : ℤ) ^ j else 0) -
         (if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0) := by
       linarith
     rw [hsub,mul_sub]
     congr 1
     . split_ifs
       . exact neg_one_pow_mul_self j
       . simp
     . split_ifs
       . exact neg_one_pow_mul_self j
       . simp
 have hrowD : ∀ j : ℕ, (hj : j < m) →
     inRowSpan (fun k : Fin (2 * m + 1) => B₁_odd m ⟨m + 1 + j, by omega⟩ k) := by
   intro j hj
   let μ₃m := part3_one m m (by omega) (by omega) (by omega : 1 + m + m = 2 * m + 1)
   by_cases hj0 : j = 0
   . subst hj0
     refine inRowSpan_congr (fun k => ?_)
       (inRowSpan_add (inRowSpan_partition μ₃m) (hrowA 0 hj))
     rw [B₁_odd_rowD m 0 hj,B₁_odd_rowA m 0 hj,P_poly_part3_one,coeff_one_sub_mul_one_sub]
     have h2m : m + m = 2 * m := by omega
     have hsign2m : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
     rw [h2m,hsign2m,zero_add]
     have hsub0 : 2 * m - 0 = 2 * m := by omega
     rw [hsub0]
     by_cases hk0 : k.val = 0
     . simp only [hk0,↓reduceIte,show (0 : ℕ) ≠ m by omega,show (0 : ℕ) ≠ 2 * m by omega]
       ring
     . by_cases hkm : k.val = m
       . simp only [hkm,↓reduceIte,show m ≠ 0 by omega,show m ≠ 2 * m by omega]
         ring
       . by_cases hk2 : k.val = 2 * m
         . simp only [hk2,↓reduceIte,show 2 * m ≠ 0 by omega,show 2 * m ≠ m by omega]
           ring
         . simp only [hk0,hkm,hk2,↓reduceIte]
           ring
   . let μ₃j := part3_one j (2 * m - j) (by omega) (by omega)
       (by omega : 1 + j + (2 * m - j) = 2 * m + 1)
     refine inRowSpan_congr (fun k => ?_)
       (inRowSpan_add (hrowA j hj)
         (inRowSpan_smul ((-1 : ℤ) ^ j)
           (inRowSpan_sub (inRowSpan_partition μ₃m) (inRowSpan_partition μ₃j))))
     rw [B₁_odd_rowD m j hj,B₁_odd_rowA m j hj,P_poly_part3_one,P_poly_part3_one, coeff_one_sub_mul_one_sub,coeff_one_sub_mul_one_sub]
     have h2m1 : m + m = 2 * m := by omega
     have h2m2 : j + (2 * m - j) = 2 * m := by omega
     have hsign : (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := neg_one_pow_sub_of_even (by omega) ⟨m, by omega⟩
     rw [h2m1,h2m2,hsign]
     have hpow_jm : (-1 : ℤ) ^ (j + m) = (-1 : ℤ) ^ j * (-1 : ℤ) ^ m := pow_add _ j m
     have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := neg_one_pow_mul_self j
     rw [hpow_jm]
     by_cases hkj : k.val = j
     . simp only [hkj,↓reduceIte,show j ≠ 0 by omega,show j ≠ m by omega, show j ≠ 2 * m - j by omega,show j ≠ 2 * m by omega]
       linear_combination hsq
     . by_cases hkm : k.val = m
       . simp only [hkm,↓reduceIte,show m ≠ 0 by omega,show m ≠ j by omega, show m ≠ 2 * m - j by omega,show m ≠ 2 * m by omega]
         ring
       . by_cases hk2 : k.val = 2 * m - j
         . simp only [hk2,↓reduceIte,show 2 * m - j ≠ 0 by omega,show 2 * m - j ≠ j by omega, show 2 * m - j ≠ m by omega,show 2 * m - j ≠ 2 * m by omega]
           linear_combination hsq
         . simp only [hkj,hkm,hk2,↓reduceIte]
           ring
 have hrow0 : inRowSpan (fun k : Fin (2 * m + 1) => B₁_odd m ⟨0, by omega⟩ k) := by
   let μ₁ := part1 (2 * m + 1) (by omega)
   have hsum_in : inRowSpan (fun k : Fin (2 * m + 1) =>
       ∑ j : Fin m, (-1 : ℤ) ^ j.val * (B₁_odd m ⟨m + 1 + j.val, by have := j.isLt; omega⟩ k -
             B₁_odd m ⟨j.val + 1, by have := j.isLt; omega⟩ k)) := by
     refine inRowSpan_sum 𝒧
       (fun j : Fin m => fun k =>
         (-1 : ℤ) ^ j.val * (B₁_odd m ⟨m + 1 + j.val, by have := j.isLt; omega⟩ k -
             B₁_odd m ⟨j.val + 1, by have := j.isLt; omega⟩ k)) ?_
     intro j _
     exact inRowSpan_smul ((-1 : ℤ) ^ j.val) (inRowSpan_sub (hrowD j.val j.isLt) (hrowA j.val j.isLt))
   refine inRowSpan_congr (fun k => ?_)
     (inRowSpan_smul ((-1 : ℤ) ^ m) (inRowSpan_sub (inRowSpan_partition μ₁) hsum_in))
   rw [B₁_odd_row0,P_poly_part1,coeff_geomAlt,if_pos k.isLt]
   have hsum_eq : ∑ j : Fin m, (-1 : ℤ) ^ j.val * (B₁_odd m ⟨m + 1 + j.val, by have := j.isLt; omega⟩ k -
           B₁_odd m ⟨j.val + 1, by have := j.isLt; omega⟩ k) =
       ∑ j ∈ 𝒞            m, ((if k.val = j then (-1 : ℤ) ^ j else 0) + (if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0) -
          (if k.val = m then 2 * (-1 : ℤ) ^ m else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < m := j.isLt
     rw [B₁_odd_rowD m j.val hj',B₁_odd_rowA m j.val hj']
     have hmul_jm : (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ (j.val + m) = (-1 : ℤ) ^ m := by rw [pow_add,<- mul_assoc,neg_one_pow_mul_self,one_mul]
     by_cases hkj : k.val = j.val
     . simp only [hkj,↓reduceIte,show j.val ≠ m by omega,show j.val ≠ 2 * m - j.val by omega]
       ring
     . by_cases hkm : k.val = m
       . simp only [hkm,↓reduceIte,show m ≠ j.val by omega,show m ≠ 2 * m - j.val by omega]
         linear_combination -2 * hmul_jm
       . by_cases hk2 : k.val = 2 * m - j.val
         . simp only [hk2,↓reduceIte,show 2 * m - j.val ≠ j.val by omega, show 2 * m - j.val ≠ m by omega]
           ring
         . simp only [hkj,hkm,hk2,↓reduceIte]
           ring
   rw [hsum_eq,𝒹,𝓐,𝓩]
   by_cases hkm : k.val < m
   . have h2 : ∑ j ∈ 𝒞 m, (if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0) = 0 := by
       refine 𝒬 fun j hj => ?_
       have hj' : j < m := 𝒡.mp hj
       rw [if_neg (by omega)]
     have h3 : ∑ j ∈ 𝒞 m, (if k.val = m then 2 * (-1 : ℤ) ^ m else 0) = 0 := by simp [show k.val ≠ m by omega]
     rw [if_pos (𝒡.mpr                hkm),h2,h3,if_neg (by omega : k.val ≠ m)]
     ring
   . by_cases hkeq : k.val = m
     . have h2 : ∑ j ∈ 𝒞 m, (if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < m := 𝒡.mp hj
         rw [if_neg (by omega)]
       rw [if_neg (by rw [𝒡]; omega),h2,if_pos hkeq,hkeq]
       simp only [↓reduceIte,𝓃,𝕹,nsmul_eq_mul]
       have hsq := neg_one_pow_mul_self (R := ℤ) m
       linear_combination (2 * (m : ℤ) + 1) * hsq
     . have hk_gt : m < k.val := by omega
       have hk_lt : k.val < 2 * m + 1 := k.isLt
       have h2 : ∑ j ∈ 𝒞            m, (if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0) = (-1 : ℤ) ^ (2 * m - k.val) := by
         have hcongr : ∀ j ∈ 𝒞 m, (if k.val = 2 * m - j then (-1 : ℤ) ^ j else 0) =
             if j = 2 * m - k.val then (-1 : ℤ) ^ j else 0 := by
           intro j hj
           have hj' : j < m := 𝒡.mp hj
           by_cases hkj : k.val = 2 * m - j
           . rw [if_pos hkj,if_pos (show j = 2 * m - k.val by omega)]
           . rw [if_neg hkj,if_neg (show j ≠ 2 * m - k.val by omega)]
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
       have h3 : ∑ j ∈ 𝒞 m, (if k.val = m then 2 * (-1 : ℤ) ^ m else 0) = 0 := by simp [hkeq]
       have hsign : (-1 : ℤ) ^ (2 * m - k.val) = (-1 : ℤ) ^ k.val := neg_one_pow_sub_of_even (by omega) ⟨m, by omega⟩
       rw [if_neg (by rw [𝒡]; omega),h2,h3,hsign,if_neg hkeq]
       ring
 have hall : ∀ r : Fin (2 * m + 1), inRowSpan (fun k => B₁_odd m r k) := by
   intro r
   by_cases hr0 : r.val = 0
   . have : r = ⟨0, by omega⟩ := Fin.ext hr0
     rw [this]
     exact hrow0
   . by_cases hrm : r.val <= m
     . have : r = ⟨(r.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
       rw [this]
       exact hrowA (r.val - 1) (by omega)
     . have : r = ⟨m + 1 + (r.val - 1 - m), by omega⟩ := Fin.ext (by dsimp; omega)
       rw [this]
       exact hrowD (r.val - 1 - m) (by omega)
 obtain ⟨R₁, hR₁⟩ := exists_matrix_of_inRowSpan (B₁_odd m) hall
 exact ⟨R₁, L₁, hR₁, hL₁, B₁_odd_det_ne_zero m⟩
lemma B₁_even_row0 (p : ℕ) (hp : 1 <= p) (k : Fin (2 * p)) :
   B₁_even p ⟨0, by omega⟩ k = if k.val = 0 then (2 * p : ℤ) else 0 := by
 simp [B₁_even]
lemma B₁_even_rowA (p j : ℕ) (hj : j < p) (k : Fin (2 * p)) :
   B₁_even p ⟨j + 1, by omega⟩ k = (if k.val = j then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0) := by
 simp only [B₁_even,𝒤]
 rw [if_neg (by omega),if_pos (by omega)]
 have hsub : j + 1 - 1 = j := by omega
 simp [hsub]
lemma B₁_even_rowB (p j : ℕ) (hj : j < p - 1) (k : Fin (2 * p)) :
   B₁_even p ⟨p + 1 + j, by omega⟩ k = (if k.val = j + 1 then (2 : ℤ) else 0) -
     (if k.val = 0 then 2 * (-1 : ℤ) ^ (j + 1) else 0) := by
 simp only [B₁_even,𝒤]
 rw [if_neg (by omega),if_neg (by omega)]
 have hsub : p + 1 + j - p = j + 1 := by omega
 simp [hsub]
lemma B₁_even_det_ne_zero (p : ℕ) (hp : 2 <= p) : (B₁_even p).det ≠ 0 := by
 let W : Matrix (Fin (2 * p)) (Fin (2 * p)) ℚ := 𝒿 fun i r =>
     if r.val = 0 then
       ((-1 : ℚ) ^ i.val) / (2 * (p : ℚ))
     else if r.val <= p then
       let j := r.val - 1;
       if 2 * p - 1 - j = i.val then (1 : ℚ) else 0
     else
       let j := r.val - p;
       ((if j = i.val then (1 : ℚ) else 0) -
         (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0)) / 2
 have hWB : W * (B₁_even p).map (𝒻 ℚ) = 1 := by
   ext i k
   simp only [𝒨,𝓥,𝔲,𝓑]
   rw [sum_fin_even p (by omega)]
   have h0 : W i ⟨0, by omega⟩ * (B₁_even p ⟨0, by omega⟩ k : ℚ) =
       if k.val = 0 then (-1 : ℚ) ^ i.val else 0 := by
     rw [B₁_even_row0 p (by omega)]
     simp only [W,𝒤,↓reduceIte]
     split_ifs with hk0
     . push_cast
       have hp0 : (2 * (p : ℚ)) ≠ 0 := by positivity
       exact div_mul_cancel₀ _ hp0
     . simp
   have hA : ∑ j : Fin p, W i ⟨j.val + 1, by have := j.isLt; omega⟩ * (B₁_even p ⟨j.val + 1, by have := j.isLt; omega⟩ k : ℚ) = ∑ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p := j.isLt
     rw [B₁_even_rowA p j.val hj']
     simp only [W,𝒤]
     rw [if_neg (by omega),if_pos (by omega)]
     simp
   have hB : ∑ j : Fin (p - 1), W i ⟨p + 1 + j.val, by have := j.isLt; omega⟩ * (B₁_even p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ k : ℚ) = ∑ j ∈ 𝒞 (p - 1), (((if j + 1 = i.val then (1 : ℚ) else 0) -
           (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)) / 2) *
           ((if k.val = j + 1 then (2 : ℚ) else 0) -
             (if k.val = 0 then 2 * (-1 : ℚ) ^ (j + 1) else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p - 1 := j.isLt
     rw [B₁_even_rowB p j.val hj']
     simp only [W,𝒤]
     rw [if_neg (by omega),if_neg (by omega)]
     have hsub : p + 1 + j.val - p = j.val + 1 := by omega
     simp [hsub]
   rw [h0,hA,hB]
   by_cases hk0 : k.val = 0
   . rw [if_pos hk0]
     have hA1 : ∑ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
         if 2 * p - 1 = i.val then (1 : ℚ) else 0 := by
       have hcongr : ∀ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
           if j = 0 then (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) else 0 := by
         intro j hj
         have hj' : j < p := 𝒡.mp hj
         rw [hk0,if_neg (by omega : 0 ≠ 2 * p - 1 - j)]
         by_cases hj0 : j = 0
         . rw [hj0]; simp
         . rw [if_neg (by omega : 0 ≠ j),if_neg hj0]; ring
       rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
       simp
     have hB1 : ∑ j ∈ 𝒞 (p - 1), (((if j + 1 = i.val then (1 : ℚ) else 0) -
           (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)) / 2) *
           ((if k.val = j + 1 then (2 : ℚ) else 0) -
             (if k.val = 0 then 2 * (-1 : ℚ) ^ (j + 1) else 0)) =
         -(∑ j ∈ 𝒞 (p - 1),
             if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) +
         (∑ j ∈ 𝒞 (p - 1),
             if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) := by
       have hcongr : ∀ j ∈ 𝒞 (p - 1), (((if j + 1 = i.val then (1 : ℚ) else 0) -
             (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)) / 2) *
             ((if k.val = j + 1 then (2 : ℚ) else 0) -
               (if k.val = 0 then 2 * (-1 : ℚ) ^ (j + 1) else 0)) =
           -(if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) + (if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) := by
         intro j _
         rw [hk0,if_neg (by omega : 0 ≠ j + 1),if_pos rfl]
         split_ifs <;> ring
       rw [𝒠 rfl hcongr,𝓐,𝔚]
     rw [hA1,hB1]
     by_cases hi0 : i.val = 0
     . have hs1 : ∑ j ∈ 𝒞 (p - 1), (if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) = 0 := by
         refine 𝒬 fun j _ => if_neg (by omega)
       have hs2 : ∑ j ∈ 𝒞 (p - 1), (if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) = 0 := by
         refine 𝒬 fun j hj => by
           have hj' : j < p - 1 := 𝒡.mp hj
           exact if_neg (by omega)
       rw [hs1,hs2,hi0,if_neg (by omega),if_pos (Fin.ext (by omega))]
       norm_num
     . by_cases hip : i.val < p
       . have hs1 : ∑ j ∈ 𝒞 (p - 1), (if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) = (-1 : ℚ) ^ i.val := by
           have hcongr : ∀ j ∈ 𝒞 (p - 1), (if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) =
               if j = i.val - 1 then (-1 : ℚ) ^ (j + 1) else 0 := by
             intro j _
             by_cases h : j + 1 = i.val
             . rw [if_pos h,if_pos (show j = i.val - 1 by omega)]
             . rw [if_neg h,if_neg (show j ≠ i.val - 1 by omega)]
           rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
           congr 1; omega
         have hs2 : ∑ j ∈ 𝒞 (p - 1), (if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) = 0 := by
           refine 𝒬 fun j hj => by
             have hj' : j < p - 1 := 𝒡.mp hj
             exact if_neg (by omega)
         rw [if_neg (by omega),hs1,hs2,if_neg (fun h => hi0 (by subst h; exact hk0))]
         ring
       . by_cases hi_top : i.val = 2 * p - 1
         . have hs1 : ∑ j ∈ 𝒞 (p - 1), (if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) = 0 := by
             refine 𝒬 fun j hj => by
               have hj' : j < p - 1 := 𝒡.mp hj
               exact if_neg (by omega)
           have hs2 : ∑ j ∈ 𝒞 (p - 1), (if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) = 0 := by
             refine 𝒬 fun j hj => by
               have hj' : j < p - 1 := 𝒡.mp hj
               exact if_neg (by omega)
           rw [hs1,hs2,if_pos hi_top.symm,hi_top,if_neg (fun h => by subst h; omega)]
           have hodd : (-1 : ℚ) ^ (2 * p - 1) = -1 := Odd.neg_one_pow ⟨p - 1, by omega⟩
           rw [hodd]
           ring
         . have hi_lt : i.val < 2 * p := i.isLt
           have hs1 : ∑ j ∈ 𝒞 (p - 1), (if j + 1 = i.val then (-1 : ℚ) ^ (j + 1) else 0) = 0 := by
             refine 𝒬 fun j hj => by
               have hj' : j < p - 1 := 𝒡.mp hj
               exact if_neg (by omega)
           have hs2 : ∑ j ∈ 𝒞 (p - 1), (if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) = (-1 : ℚ) ^ (2 * p - 1 - i.val) := by
             have hcongr : ∀ j ∈ 𝒞 (p - 1), (if 2 * p - 1 - (j + 1) = i.val then (-1 : ℚ) ^ (j + 1) else 0) =
                 if j = 2 * p - 2 - i.val then (-1 : ℚ) ^ (j + 1) else 0 := by
               intro j hj
               have hj' : j < p - 1 := 𝒡.mp hj
               by_cases h : 2 * p - 1 - (j + 1) = i.val
               . rw [if_pos h,if_pos (show j = 2 * p - 2 - i.val by omega)]
               . rw [if_neg h,if_neg (show j ≠ 2 * p - 2 - i.val by omega)]
             rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
             congr 1; omega
           have hsign : (-1 : ℚ) ^ (2 * p - 1 - i.val) = -((-1 : ℚ) ^ i.val) := neg_one_pow_sub_of_odd (by omega) ⟨p - 1, by omega⟩
           rw [if_neg (by omega),hs1,hs2,hsign,if_neg (fun h => hi0 (by subst h; exact hk0))]
           ring
   . rw [if_neg hk0,zero_add]
     by_cases hkp : k.val < p
     . have hA1 : ∑ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
           if 2 * p - 1 - k.val = i.val then (1 : ℚ) else 0 := by
         have hcongr : ∀ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
             if k.val = j then (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) else 0 := by
           intro j hj
           have hj' : j < p := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ 2 * p - 1 - j)]
           split_ifs <;> ring
         rw [𝒠 rfl hcongr,𝓩,if_pos (𝒡.mpr hkp)]
       have hB1 : ∑ j ∈ 𝒞 (p - 1), (((if j + 1 = i.val then (1 : ℚ) else 0) -
             (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)) / 2) *
             ((if k.val = j + 1 then (2 : ℚ) else 0) -
               (if k.val = 0 then 2 * (-1 : ℚ) ^ (j + 1) else 0)) =
           (if k.val = i.val then (1 : ℚ) else 0) -
             (if 2 * p - 1 - k.val = i.val then (1 : ℚ) else 0) := by
         have hcongr : ∀ j ∈ 𝒞 (p - 1), (((if j + 1 = i.val then (1 : ℚ) else 0) -
               (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)) / 2) *
               ((if k.val = j + 1 then (2 : ℚ) else 0) -
                 (if k.val = 0 then 2 * (-1 : ℚ) ^ (j + 1) else 0)) =
             if j = k.val - 1 then
               (if j + 1 = i.val then (1 : ℚ) else 0) -
                 (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)
             else 0 := by
           intro j _
           rw [if_neg hk0]
           by_cases hkj : k.val = j + 1
           . rw [if_pos hkj,if_pos (show j = k.val - 1 by omega)]; ring
           . rw [if_neg hkj,if_neg (show j ≠ k.val - 1 by omega)]; ring
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : k.val - 1 + 1 = k.val := by omega
         rw [hsub]
       rw [hA1,hB1]
       have hcancel : (if 2 * p - 1 - k.val = i.val then (1 : ℚ) else 0) + ((if k.val = i.val then (1 : ℚ) else 0) -
             (if 2 * p - 1 - k.val = i.val then (1 : ℚ) else 0)) =
           if k.val = i.val then (1 : ℚ) else 0 := by ring
       rw [hcancel]
       by_cases hki : k.val = i.val
       . rw [if_pos hki,if_pos (Fin.ext hki.symm)]
       . rw [if_neg hki,if_neg (fun h => hki (by subst h; rfl))]
     . have hk_lt : k.val < 2 * p := k.isLt
       have hB0 : ∑ j ∈ 𝒞 (p - 1), (((if j + 1 = i.val then (1 : ℚ) else 0) -
             (if 2 * p - 1 - (j + 1) = i.val then (1 : ℚ) else 0)) / 2) *
             ((if k.val = j + 1 then (2 : ℚ) else 0) -
               (if k.val = 0 then 2 * (-1 : ℚ) ^ (j + 1) else 0)) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < p - 1 := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ j + 1),if_neg hk0]
         ring
       have hA1 : ∑ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
           if k.val = i.val then (1 : ℚ) else 0 := by
         have hcongr : ∀ j ∈ 𝒞 p, (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0) * ((if k.val = j then (1 : ℚ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
             if j = 2 * p - 1 - k.val then
               (if 2 * p - 1 - j = i.val then (1 : ℚ) else 0)
             else 0 := by
           intro j hj
           have hj' : j < p := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ j)]
           by_cases hkj : k.val = 2 * p - 1 - j
           . rw [if_pos hkj,if_pos (show j = 2 * p - 1 - k.val by omega)]; ring
           . rw [if_neg hkj,if_neg (show j ≠ 2 * p - 1 - k.val by omega)]; ring
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : 2 * p - 1 - (2 * p - 1 - k.val) = k.val := by omega
         rw [hsub]
       rw [hA1,hB0,add_zero]
       by_cases hki : k.val = i.val
       . rw [if_pos hki,if_pos (Fin.ext hki.symm)]
       . rw [if_neg hki,if_neg (fun h => hki (by subst h; rfl))]
 have hdetQ : ((B₁_even p).map (𝒻 ℚ)).det ≠ 0 := by
   intro h0
   have h1 := congr_arg ĺ hWB
   rw [𝒶,h0,mul_zero,𝓠] at h1
   exact zero_ne_one h1
 intro h0
 apply hdetQ
 change ((𝒻 ℚ).mapMatrix (B₁_even p)).det = 0
 rw [<- RingHom.map_det,h0,map_zero]
theorem exists_H_basis_even (p : ℕ) (hp : 2 <= p) :
   ∃ (R₁ : Matrix (Fin (2 * p)) (𝒢 (2 * p)) ℤ)
     (L₁ : Matrix (𝒢 (2 * p)) (Fin (2 * p)) ℤ),
     R₁ * H_mat (2 * p) = B₁_even p ∧
     L₁ * B₁_even p = H_mat (2 * p) ∧
     (B₁_even p).det ≠ 0 := by
 have hn1 : 1 <= 2 * p := by omega
 let L₁ : Matrix (𝒢             (2 * p)) (Fin (2 * p)) ℤ := 𝒿         fun μ r =>
     if r.val = 0 then
       (P_poly μ).eval (-1) / (2 * p : ℤ)
     else if r.val <= p then
       let j := r.val - 1;
       (P_poly μ).coeff (2 * p - 1 - j)
     else
       let j := r.val - p;
       ((P_poly μ).coeff j - (P_poly μ).coeff (2 * p - 1 - j)) / 2
 have hL₁ : L₁ * B₁_even p = H_mat (2 * p) := by
   ext μ k
   simp only [𝒨,H_mat,𝒤]
   rw [sum_fin_even p (by omega)]
   have hsymm : ∀ j < p, (2 : ℤ) ∣ ((P_poly μ).coeff j - (P_poly μ).coeff (2 * p - 1 - j)) := by
     intro j hj
     have hs := coeff_P_poly_symm hn1 μ (show j < 2 * p by omega)
     rw [hs]
     have hfac : (P_poly μ).coeff j -
         (-1 : ℤ) ^ (2 * p + μ.parts.card) * (P_poly μ).coeff j =
         (1 - (-1 : ℤ) ^ (2 * p + μ.parts.card)) * (P_poly μ).coeff j := by ring
     rw [hfac]
     exact dvd_mul_of_dvd_left (two_dvd_one_sub_neg_one_pow _) _
   have hdvd0 : (2 * p : ℤ) ∣ (P_poly μ).eval (-1) := by
     have h := eval_neg_one_P_poly_dvd hn1 μ
     have hcast : ((2 * p : ℕ) : ℤ) = (2 * p : ℤ) := by push_cast; rfl
     rw [hcast] at h
     exact h
   have h0 : L₁ μ ⟨0, by omega⟩ * B₁_even p ⟨0, by omega⟩ k =
       if k.val = 0 then (P_poly μ).eval (-1) else 0 := by
     rw [B₁_even_row0 p (by omega)]
     simp only [L₁,𝒤,↓reduceIte]
     split_ifs with hk0
     . exact 𝓪 hdvd0
     . simp
   have hA : ∑ j : Fin p, L₁ μ ⟨j.val + 1, by have := j.isLt; omega⟩ * B₁_even p ⟨j.val + 1, by have := j.isLt; omega⟩ k = ∑ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if k.val = j then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p := j.isLt
     rw [B₁_even_rowA p j.val hj']
     simp only [L₁,𝒤]
     rw [if_neg (by omega),if_pos (by omega)]
     simp
   have hB : ∑ j : Fin (p - 1), L₁ μ ⟨p + 1 + j.val, by have := j.isLt; omega⟩ * B₁_even p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ k = ∑ j ∈ 𝒞 (p - 1), (((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) / 2) * ((if k.val = j + 1 then (2 : ℤ) else 0) -
             (if k.val = 0 then 2 * (-1 : ℤ) ^ (j + 1) else 0)) := by
     rw [<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p - 1 := j.isLt
     rw [B₁_even_rowB p j.val hj']
     simp only [L₁,𝒤]
     rw [if_neg (by omega),if_neg (by omega)]
     have hsub : p + 1 + j.val - p = j.val + 1 := by omega
     simp [hsub]
   rw [h0,hA,hB]
   by_cases hk0 : k.val = 0
   . rw [if_pos hk0,hk0]
     have hA1 : ∑ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if 0 = j then (1 : ℤ) else 0) + (if 0 = 2 * p - 1 - j then 1 else 0)) = (P_poly μ).coeff (2 * p - 1) := by
       have hcongr : ∀ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if 0 = j then (1 : ℤ) else 0) + (if 0 = 2 * p - 1 - j then 1 else 0)) =
           if j = 0 then (P_poly μ).coeff (2 * p - 1 - j) else 0 := by
         intro j hj
         have hj' : j < p := 𝒡.mp hj
         rw [if_neg (by omega : 0 ≠ 2 * p - 1 - j)]
         by_cases hj0 : j = 0
         . rw [hj0]; simp
         . rw [if_neg (by omega : 0 ≠ j),if_neg hj0]; ring
       rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
       simp
     have hB1 : ∑ j ∈ 𝒞 (p - 1), (((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) / 2) * ((if 0 = j + 1 then (2 : ℤ) else 0) -
             (if 0 = 0 then 2 * (-1 : ℤ) ^ (j + 1) else 0)) =
         -(∑ j ∈ 𝒞 (p - 1), ((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) * (-1 : ℤ) ^ (j + 1)) := by
       rw [<- 𝔚]
       refine 𝒠 rfl fun j hj => ?_
       have hj' : j < p - 1 := 𝒡.mp hj
       rw [if_neg (by omega : 0 ≠ j + 1),if_pos rfl,zero_sub,mul_neg,<- mul_assoc, 𝓪 (hsymm (j + 1) (by omega))]
     rw [hA1,hB1]
     have hsplit : ∀ f : ℕ -> ℤ, ∑ j ∈ 𝒞 p, f j = f 0 + ∑ j ∈ 𝒞 (p - 1), f (1 + j) := by
       intro f
       have hp_eq : p = 1 + (p - 1) := by omega
       conv_lhs => rw [hp_eq]
       rw [𝔂,𝕯]
     have heval : (P_poly μ).eval (-1) = ((P_poly μ).coeff 0 - (P_poly μ).coeff (2 * p - 1)) + ∑ j ∈ 𝒞 (p - 1), ((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) * (-1 : ℤ) ^ (j + 1) := by
       rw [eval_neg_one_P_poly_eq_sum hn1 μ,sum_range_even p,hsplit]
       congr 1
       . have hodd : (-1 : ℤ) ^ (2 * p - 1) = -1 := Odd.neg_one_pow ⟨p - 1, by omega⟩
         simp [hodd]
         ring
       . refine 𝒠 rfl fun j hj => ?_
         have hj' : j < p - 1 := 𝒡.mp hj
         have h1 : 1 + j = j + 1 := by omega
         rw [h1]
         have hsign : (-1 : ℤ) ^ (2 * p - 1 - (j + 1)) = -((-1 : ℤ) ^ (j + 1)) := neg_one_pow_sub_of_odd (by omega) ⟨p - 1, by omega⟩
         rw [hsign]
         ring
     rw [heval]
     ring
   . rw [if_neg hk0,zero_add]
     by_cases hkp : k.val < p
     . have hA1 : ∑ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if k.val = j then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) = (P_poly μ).coeff (2 * p - 1 - k.val) := by
         have hcongr : ∀ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if k.val = j then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
             if k.val = j then (P_poly μ).coeff (2 * p - 1 - j) else 0 := by
           intro j hj
           have hj' : j < p := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ 2 * p - 1 - j)]
           split_ifs <;> ring
         rw [𝒠 rfl hcongr,𝓩,if_pos (𝒡.mpr hkp)]
       have hB1 : ∑ j ∈ 𝒞 (p - 1), (((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) / 2) * ((if k.val = j + 1 then (2 : ℤ) else 0) -
               (if k.val = 0 then 2 * (-1 : ℤ) ^ (j + 1) else 0)) =
           (P_poly μ).coeff k.val - (P_poly μ).coeff (2 * p - 1 - k.val) := by
         have hcongr : ∀ j ∈ 𝒞 (p - 1), (((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) / 2) * ((if k.val = j + 1 then (2 : ℤ) else 0) -
                 (if k.val = 0 then 2 * (-1 : ℤ) ^ (j + 1) else 0)) =
             if j = k.val - 1 then
               (P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))
             else 0 := by
           intro j hj
           have hj' : j < p - 1 := 𝒡.mp hj
           rw [if_neg hk0,sub_zero]
           by_cases hkj : k.val = j + 1
           . rw [if_pos hkj,if_pos (show j = k.val - 1 by omega)]
             exact 𝓪 (hsymm (j + 1) (by omega))
           . rw [if_neg hkj,if_neg (show j ≠ k.val - 1 by omega)]; simp
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : k.val - 1 + 1 = k.val := by omega
         rw [hsub]
       rw [hA1,hB1]
       ring
     . have hk_lt : k.val < 2 * p := k.isLt
       have hB0 : ∑ j ∈ 𝒞 (p - 1), (((P_poly μ).coeff (j + 1) - (P_poly μ).coeff (2 * p - 1 - (j + 1))) / 2) * ((if k.val = j + 1 then (2 : ℤ) else 0) -
               (if k.val = 0 then 2 * (-1 : ℤ) ^ (j + 1) else 0)) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < p - 1 := 𝒡.mp hj
         rw [if_neg (by omega : k.val ≠ j + 1),if_neg hk0]
         ring
       have hA1 : ∑ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if k.val = j then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) = (P_poly μ).coeff k.val := by
         have hcongr : ∀ j ∈ 𝒞 p, (P_poly μ).coeff (2 * p - 1 - j) * ((if k.val = j then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - j then 1 else 0)) =
             if j = 2 * p - 1 - k.val then (P_poly μ).coeff (2 * p - 1 - j) else 0 := by
           intro j hj
           have hj' : j < p := 𝒡.mp hj
           rw [if_neg (by omega : k.val ≠ j)]
           by_cases hkj : k.val = 2 * p - 1 - j
           . rw [if_pos hkj,if_pos (show j = 2 * p - 1 - k.val by omega)]; ring
           . rw [if_neg hkj,if_neg (show j ≠ 2 * p - 1 - k.val by omega)]; ring
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : 2 * p - 1 - (2 * p - 1 - k.val) = k.val := by omega
         rw [hsub]
       rw [hA1,hB0,add_zero]
 have hrowA : ∀ j : ℕ, (hj : j < p) →
     inRowSpan (fun k : Fin (2 * p) => B₁_even p ⟨j + 1, by omega⟩ k) := by
   intro j hj
   by_cases hj0 : j = 0
   . subst hj0
     let μ₂ := part2 1 (2 * p - 1) (by omega) (by omega) (by omega : 1 + (2 * p - 1) = 2 * p)
     refine inRowSpan_congr (fun k => ?_) (inRowSpan_partition μ₂)
     rw [B₁_even_rowA p 0 hj,P_poly_part2,coeff_geomAlt_mul_one_sub]
     have hk_lt : k.val < 2 * p := k.isLt
     have hodd : (-1 : ℤ) ^ (2 * p - 1) = -1 := Odd.neg_one_pow ⟨p - 1, by omega⟩
     by_cases hk0 : k.val = 0
     . simp [hk0,show ¬(2 * p - 1 <= 0) by omega]
       omega
     . by_cases hkt : k.val = 2 * p - 1
       . simp [hkt,show ¬(2 * p - 1 < 1) by omega, show 2 * p - 1 < 1 + (2 * p - 1) by omega,hodd]
         omega
       . simp [hk0,hkt,show ¬(k.val < 1) by omega]
         omega
   . let μ₂a := part2 (j + 1) (2 * p - 1 - j) (by omega) (by omega)
       (by omega : j + 1 + (2 * p - 1 - j) = 2 * p)
     let μ₂b := part2 j (2 * p - j) (by omega) (by omega) (by omega : j + (2 * p - j) = 2 * p)
     refine inRowSpan_congr (fun k => ?_)
       (inRowSpan_smul ((-1 : ℤ) ^ j)
         (inRowSpan_sub (inRowSpan_partition μ₂a) (inRowSpan_partition μ₂b)))
     rw [B₁_even_rowA p j hj,P_poly_part2,P_poly_part2, coeff_geomAlt_mul_one_sub,coeff_geomAlt_mul_one_sub]
     have hk_lt : k.val < 2 * p := k.isLt
     have hdiff1 : (if k.val < j + 1 then (-1 : ℤ) ^ k.val else 0) -
         (if k.val < j then (-1 : ℤ) ^ k.val else 0) =
         if k.val = j then (-1 : ℤ) ^ j else 0 := by
       by_cases hkj : k.val = j
       . simp [hkj]
       . by_cases hlt : k.val < j
         . simp [hkj,hlt,show k.val < j + 1 by omega]
         . simp [hkj,hlt,show ¬(k.val < j + 1) by omega]
     have hdiff2 :
         (if 2 * p - 1 - j <= k.val /\ k.val < j + 1 + (2 * p - 1 - j) then (-1 : ℤ) ^ k.val else 0) -
         (if 2 * p - j <= k.val /\ k.val < j + (2 * p - j) then (-1 : ℤ) ^ k.val else 0) =
         -(if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) := by
       have hsign : (-1 : ℤ) ^ (2 * p - 1 - j) = -((-1 : ℤ) ^ j) := neg_one_pow_sub_of_odd (by omega) ⟨p - 1, by omega⟩
       by_cases hk2 : k.val = 2 * p - 1 - j
       . simp [hk2,show ¬(2 * p - j <= 2 * p - 1 - j) by omega, show 2 * p - 1 - j < j + 1 + (2 * p - 1 - j) by omega,hsign]
       . by_cases hge : 2 * p - j <= k.val
         . simp [hk2,hge,show 2 * p - 1 - j <= k.val by omega, show k.val < j + 1 + (2 * p - 1 - j) by omega, show k.val < j + (2 * p - j) by omega]
         . simp [hk2,hge,show ¬(2 * p - 1 - j <= k.val) by omega]
     have hsub :
         ((if k.val < j + 1 then (-1 : ℤ) ^ k.val else 0) -
           (if 2 * p - 1 - j <= k.val /\ k.val < j + 1 + (2 * p - 1 - j) then (-1 : ℤ) ^ k.val else 0)) -
         ((if k.val < j then (-1 : ℤ) ^ k.val else 0) -
           (if 2 * p - j <= k.val /\ k.val < j + (2 * p - j) then (-1 : ℤ) ^ k.val else 0)) =
         (if k.val = j then (-1 : ℤ) ^ j else 0) +
         (if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) := by
       linarith
     rw [hsub,mul_add]
     congr 1
     . split_ifs
       . exact neg_one_pow_mul_self j
       . simp
     . split_ifs
       . exact neg_one_pow_mul_self j
       . simp
 have hrowB : ∀ j : ℕ, (hj : j < p - 1) →
     inRowSpan (fun k : Fin (2 * p) => B₁_even p ⟨p + 1 + j, by omega⟩ k) := by
   intro j hj
   let a := j + 1
   let μ₃ := part3_one a (2 * p - 1 - a) (by omega) (by omega)
     (by omega : 1 + a + (2 * p - 1 - a) = 2 * p)
   refine inRowSpan_congr (fun k => ?_)
     (inRowSpan_smul (-((-1 : ℤ) ^ a))
       (inRowSpan_sub
         (inRowSpan_add (inRowSpan_partition μ₃) (hrowA 0 (by omega)))
         (inRowSpan_smul ((-1 : ℤ) ^ a) (hrowA a (by omega)))))
   rw [B₁_even_rowB p j hj,B₁_even_rowA p 0 (by omega),B₁_even_rowA p a (by omega), P_poly_part3_one,coeff_one_sub_mul_one_sub]
   have hsum_a : a + (2 * p - 1 - a) = 2 * p - 1 := by omega
   have hodd : (-1 : ℤ) ^ (2 * p - 1) = -1 := Odd.neg_one_pow ⟨p - 1, by omega⟩
   have hsign : (-1 : ℤ) ^ (2 * p - 1 - a) = -((-1 : ℤ) ^ a) := neg_one_pow_sub_of_odd (by omega) ⟨p - 1, by omega⟩
   have hsub0 : 2 * p - 1 - 0 = 2 * p - 1 := by omega
   have hsq : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := neg_one_pow_mul_self a
   rw [hsum_a,hodd,hsign,hsub0]
   change -((-1 : ℤ) ^ a) * (((if k.val = 0 then (1 : ℤ) else 0) -
       (if k.val = a then (-1 : ℤ) ^ a else 0) -
       (if k.val = 2 * p - 1 - a then -((-1 : ℤ) ^ a) else 0) +
       (if k.val = 2 * p - 1 then (-1 : ℤ) else 0)) +
      ((if k.val = 0 then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 then (1 : ℤ) else 0)) -
      (-1 : ℤ) ^ a * ((if k.val = a then (1 : ℤ) else 0) + (if k.val = 2 * p - 1 - a then (1 : ℤ) else 0))) =
     (if k.val = a then (2 : ℤ) else 0) - (if k.val = 0 then 2 * (-1 : ℤ) ^ a else 0)
   by_cases hk0 : k.val = 0
   . simp only [hk0,↓reduceIte,show (0 : ℕ) ≠ a by omega, show (0 : ℕ) ≠ 2 * p - 1 - a by omega,show (0 : ℕ) ≠ 2 * p - 1 by omega]
     ring
   . by_cases hka : k.val = a
     . simp only [hka,↓reduceIte,show a ≠ 0 by omega,show a ≠ 2 * p - 1 - a by omega, show a ≠ 2 * p - 1 by omega]
       linear_combination 2 * hsq
     . by_cases hk2 : k.val = 2 * p - 1 - a
       . simp only [hk2,↓reduceIte,show 2 * p - 1 - a ≠ 0 by omega, show 2 * p - 1 - a ≠ a by omega,show 2 * p - 1 - a ≠ 2 * p - 1 by omega]
         ring
       . by_cases hkt : k.val = 2 * p - 1
         . simp only [hkt,↓reduceIte,show 2 * p - 1 ≠ 0 by omega, show 2 * p - 1 ≠ a by omega,show 2 * p - 1 ≠ 2 * p - 1 - a by omega]
           ring
         . simp only [hk0,hka,hk2,hkt,↓reduceIte]
           ring
 have hrow0 : inRowSpan (fun k : Fin (2 * p) => B₁_even p ⟨0, by omega⟩ k) := by
   let μ₁ := part1 (2 * p) (by omega)
   have hsumA : inRowSpan (fun k : Fin (2 * p) =>
       ∑ j : Fin p, (-1 : ℤ) ^ j.val * B₁_even p ⟨j.val + 1, by have := j.isLt; omega⟩ k) := by
     refine inRowSpan_sum 𝒧
       (fun j : Fin p => fun k => (-1 : ℤ) ^ j.val * B₁_even p ⟨j.val + 1, by have := j.isLt; omega⟩ k) ?_
     intro j _
     exact inRowSpan_smul ((-1 : ℤ) ^ j.val) (hrowA j.val j.isLt)
   have hsumB : inRowSpan (fun k : Fin (2 * p) =>
       ∑ j : Fin (p - 1), (-1 : ℤ) ^ (j.val + 1) * B₁_even p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ k) := by
     refine inRowSpan_sum 𝒧
       (fun j : Fin (p - 1) => fun k => (-1 : ℤ) ^ (j.val + 1) * B₁_even p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ k) ?_
     intro j _
     exact inRowSpan_smul ((-1 : ℤ) ^ (j.val + 1)) (hrowB j.val j.isLt)
   refine inRowSpan_congr (fun k => ?_)
     (inRowSpan_sub (inRowSpan_add (inRowSpan_partition μ₁) hsumA) hsumB)
   rw [B₁_even_row0 p (by omega),P_poly_part1,coeff_geomAlt,if_pos k.isLt]
   have hA_eq : ∑ j : Fin p, (-1 : ℤ) ^ j.val * B₁_even p ⟨j.val + 1, by have := j.isLt; omega⟩ k = (∑ j ∈ 𝒞 p, if k.val = j then (-1 : ℤ) ^ j else 0) + (∑ j ∈ 𝒞 p, if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) := by
     rw [<- 𝓐,<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p := j.isLt
     rw [B₁_even_rowA p j.val hj']
     split_ifs <;> ring
   have hB_eq : ∑ j : Fin (p - 1), (-1 : ℤ) ^ (j.val + 1) * B₁_even p ⟨p + 1 + j.val, by have := j.isLt; omega⟩ k = (∑ j ∈ 𝒞 (p - 1), if k.val = j + 1 then 2 * (-1 : ℤ) ^ (j + 1) else 0) -
       (∑ j ∈ 𝒞 (p - 1), if k.val = 0 then (2 : ℤ) else 0) := by
     rw [<- 𝒹,<- Fin.sum_univ_eq_sum_range]
     refine 𝒠 rfl fun j _ => ?_
     have hj' : j.val < p - 1 := j.isLt
     rw [B₁_even_rowB p j.val hj']
     have hsq : (-1 : ℤ) ^ (j.val + 1) * (-1 : ℤ) ^ (j.val + 1) = 1 := neg_one_pow_mul_self (j.val + 1)
     by_cases hk0 : k.val = 0
     . simp only [hk0,↓reduceIte,show (0 : ℕ) ≠ j.val + 1 by omega]
       linear_combination -2 * hsq
     . by_cases hkj : k.val = j.val + 1
       . simp only [hkj,↓reduceIte,show j.val + 1 ≠ 0 by omega]
         ring
       . simp only [hk0,hkj,↓reduceIte]
         ring
   rw [hA_eq,hB_eq,𝓩]
   by_cases hk0 : k.val = 0
   . have h2 : ∑ j ∈ 𝒞 p, (if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) = 0 := by
       refine 𝒬 fun j hj => ?_
       have hj' : j < p := 𝒡.mp hj
       rw [if_neg (by omega)]
     have h3 : ∑ j ∈ 𝒞 (p - 1), (if k.val = j + 1 then 2 * (-1 : ℤ) ^ (j + 1) else 0) = 0 := by
       refine 𝒬 fun j _ => if_neg (by omega)
     rw [if_pos (𝒡.mpr (by omega)),h2,h3,hk0]
     simp only [↓reduceIte,pow_zero,𝓃,𝕹,nsmul_eq_mul]
     have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
       rw [Nat.cast_sub (by omega)]
       simp
     rw [hp_cast]
     ring
   . by_cases hkp : k.val < p
     . have h2 : ∑ j ∈ 𝒞 p, (if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < p := 𝒡.mp hj
         rw [if_neg (by omega)]
       have h3 : ∑ j ∈ 𝒞 (p - 1), (if k.val = j + 1 then 2 * (-1 : ℤ) ^ (j + 1) else 0) = 2 * (-1 : ℤ) ^ k.val := by
         have hcongr : ∀ j ∈ 𝒞 (p - 1), (if k.val = j + 1 then 2 * (-1 : ℤ) ^ (j + 1) else 0) =
             if j = k.val - 1 then 2 * (-1 : ℤ) ^ (j + 1) else 0 := by
           intro j _
           by_cases h : k.val = j + 1
           . rw [if_pos h,if_pos (show j = k.val - 1 by omega)]
           . rw [if_neg h,if_neg (show j ≠ k.val - 1 by omega)]
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
         have hsub : k.val - 1 + 1 = k.val := by omega
         rw [hsub]
       have h4 : ∑ j ∈ 𝒞            (p - 1), (if k.val = 0 then (2 : ℤ) else 0) = 0 := by simp [hk0]
       rw [if_pos (𝒡.mpr hkp),h2,h3,h4,if_neg hk0]
       ring
     . have hk_lt : k.val < 2 * p := k.isLt
       have h2 : ∑ j ∈ 𝒞 p, (if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) = (-1 : ℤ) ^ (2 * p - 1 - k.val) := by
         have hcongr : ∀ j ∈ 𝒞 p, (if k.val = 2 * p - 1 - j then (-1 : ℤ) ^ j else 0) =
             if j = 2 * p - 1 - k.val then (-1 : ℤ) ^ j else 0 := by
           intro j hj
           have hj' : j < p := 𝒡.mp hj
           by_cases hkj : k.val = 2 * p - 1 - j
           . rw [if_pos hkj,if_pos (show j = 2 * p - 1 - k.val by omega)]
           . rw [if_neg hkj,if_neg (show j ≠ 2 * p - 1 - k.val by omega)]
         rw [𝒠 rfl hcongr,𝓎, if_pos (𝒡.mpr (by omega))]
       have h3 : ∑ j ∈ 𝒞 (p - 1), (if k.val = j + 1 then 2 * (-1 : ℤ) ^ (j + 1) else 0) = 0 := by
         refine 𝒬 fun j hj => ?_
         have hj' : j < p - 1 := 𝒡.mp hj
         rw [if_neg (by omega)]
       have h4 : ∑ j ∈ 𝒞 (p - 1), (if k.val = 0 then (2 : ℤ) else 0) = 0 := by simp [hk0]
       have hsign : (-1 : ℤ) ^ (2 * p - 1 - k.val) = -((-1 : ℤ) ^ k.val) := neg_one_pow_sub_of_odd (by omega) ⟨p - 1, by omega⟩
       rw [if_neg (by rw [𝒡]; omega),h2,h3,h4,hsign,if_neg hk0]
       ring
 have hall : ∀ r : Fin (2 * p), inRowSpan (fun k => B₁_even p r k) := by
   intro r
   by_cases hr0 : r.val = 0
   . have : r = ⟨0, by omega⟩ := Fin.ext hr0
     rw [this]
     exact hrow0
   . by_cases hrp : r.val <= p
     . have : r = ⟨(r.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
       rw [this]
       exact hrowA (r.val - 1) (by omega)
     . have : r = ⟨p + 1 + (r.val - 1 - p), by omega⟩ := Fin.ext (by dsimp; omega)
       rw [this]
       exact hrowB (r.val - 1 - p) (by omega)
 obtain ⟨R₁, hR₁⟩ := exists_matrix_of_inRowSpan (B₁_even p) hall
 exact ⟨R₁, L₁, hR₁, hL₁, B₁_even_det_ne_zero p hp⟩
end Mod2
namespace Mod3
lemma monic_X_add_one : (X + (1 : Polynomial ℤ)).Monic := by simpa using monic_X_add_C (1 : ℤ)
lemma X_add_one_dvd_F_poly {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (X + (1 : Polynomial ℤ)) ∣ F_poly μ := by
 have hne : μ.parts ≠ 0 := by
   intro h0
   have hs := μ.parts_sum
   rw [h0,𝔡] at hs
   omega
 obtain ⟨a, ha⟩ := 𝓬 hne
 have hdvd1 : (X + (1 : Polynomial ℤ)) ∣ (1 : Polynomial ℤ) - (-X) ^ a := by
   have hX1 : X + (1 : Polynomial ℤ) = X - C (-1 : ℤ) := by simp [sub_eq_add_neg]
   rw [hX1,dvd_iff_isRoot,IsRoot.def]
   simp
 have hdvd2 : ((1 : Polynomial ℤ) - (-X) ^ a) ∣ F_poly μ := by
   unfold F_poly
   exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ ha)
 exact hdvd1.trans hdvd2
lemma X_add_one_mul_P_poly {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (X + (1 : Polynomial ℤ)) * P_poly μ = F_poly μ := by
 unfold P_poly
 have hmod : F_poly μ %ₘ (X + (1 : Polynomial ℤ)) = 0 := (modByMonic_eq_zero_iff_dvd monic_X_add_one).mpr (X_add_one_dvd_F_poly hn μ)
 have hdiv := modByMonic_add_div (F_poly μ) (X + 1)
 rw [hmod,zero_add] at hdiv
 exact hdiv
lemma natDegree_prod_one_sub_neg_X_pow (s : Multiset ℕ) :
   ((s.map fun a => (1 : Polynomial ℤ) - (-X) ^ a).prod).natDegree <= s.sum := by
 induction s using 𝓺 with
 | empty => simp
 | cons a s ih =>
   simp only [𝓔,𝓌,𝕌]
   calc
     (((1 : Polynomial ℤ) - (-X) ^ a) * (s.map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod).natDegree
         <= ((1 : Polynomial ℤ) - (-X) ^ a).natDegree + ((s.map fun b => (1 : Polynomial ℤ) - (-X) ^ b).prod).natDegree :=
       natDegree_mul_le
     _ <= a + s.sum := by
       apply 𝖛 _ ih
       have h1 : ((1 : Polynomial ℤ) - (-X) ^ a).natDegree ≤
           max (1 : Polynomial ℤ).natDegree ((-X) ^ a).natDegree :=
         natDegree_sub_le _ _
       have h2 : ((-X : Polynomial ℤ) ^ a).natDegree <= a := by
         calc
           ((-X : Polynomial ℤ) ^ a).natDegree
               <= a * (-X : Polynomial ℤ).natDegree := natDegree_pow_le
           _ = a := by simp
       have h3 : (1 : Polynomial ℤ).natDegree = 0 := natDegree_one
       omega
lemma natDegree_P_poly_lt {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (P_poly μ).natDegree < n := by
 by_cases hP : P_poly μ = 0
 . rw [hP,natDegree_zero]; omega
 . have hmul := X_add_one_mul_P_poly hn μ
   have hX1ne : (X + (1 : Polynomial ℤ)) ≠ 0 := monic_X_add_one.ne_zero
   have hdegX1 : (X + (1 : Polynomial ℤ)).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
   have hdegF : (F_poly μ).natDegree <= n := by
     unfold F_poly
     simpa [μ.parts_sum] using natDegree_prod_one_sub_neg_X_pow μ.parts
   have hdegMul : ((X + (1 : Polynomial ℤ)) * P_poly μ).natDegree = 1 + (P_poly μ).natDegree := by
     rw [natDegree_mul hX1ne hP,hdegX1]
   rw [hmul] at hdegMul
   omega
lemma natDegree_Q_u_lt {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   (Q_u μ).natDegree < n := by
 unfold Q_u
 have h1 : (((conjClass μ).card : ℤ) • (P_poly μ).comp (X - 1)).natDegree ≤
     ((P_poly μ).comp (X - 1)).natDegree :=
   natDegree_smul_le _ _
 have h2 : ((P_poly μ).comp (X - 1)).natDegree ≤
     (P_poly μ).natDegree * (X - (1 : Polynomial ℤ)).natDegree :=
   natDegree_comp_le
 have h3 : (X - (1 : Polynomial ℤ)).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
 rw [h3,mul_one] at h2
 exact lt_of_le_of_lt (le_trans h1 h2) (natDegree_P_poly_lt hn μ)
lemma prod_map_comp (s : Multiset ℕ) (f : ℕ -> Polynomial ℤ) (g : Polynomial ℤ) :
   ((s.map f).prod).comp g = (s.map fun a => (f a).comp g).prod := by
 induction s using 𝓺 with
 | empty => simp
 | cons a s ih => simp [𝓔,𝓌,mul_comp,ih]
lemma X_mul_Q_u {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) :
   X * Q_u μ = ((conjClass μ).card : ℤ) •
       (μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod := by
 unfold Q_u
 rw [mul_smul_comm]
 congr 1
 have hcomp : X * (P_poly μ).comp (X - 1) = ((X + 1) * P_poly μ).comp (X - 1) := by
   simp [mul_comp,add_comp,X_comp,one_comp]
 rw [hcomp,X_add_one_mul_P_poly hn μ]
 unfold F_poly
 rw [prod_map_comp]
 congr 1
 apply 𝕃 rfl
 intro a _
 simp only [sub_comp,one_comp,pow_comp, neg_comp,X_comp]
 have hneg : -(X - (1 : Polynomial ℤ)) = 1 - X := by ring
 rw [hneg]
lemma Q_u_comp_X_add_one {n : ℕ} (μ : 𝒢             n) :
   (Q_u μ).comp (X + 1) = ((conjClass μ).card : ℤ) • P_poly μ := by
 unfold Q_u
 rw [smul_eq_C_mul,mul_comp,C_comp,<- smul_eq_C_mul, comp_assoc]
 have hsub : (X - (1 : Polynomial ℤ)).comp (X + 1) = X := by simp [sub_comp,X_comp,one_comp]
 rw [hsub,comp_X]
lemma coeff_X_add_one_pow (s k : ℕ) :
   ((X + (1 : Polynomial ℤ)) ^ s).coeff k = (𝒜 s k : ℤ) := by
 induction s generalizing k with
 | zero =>
   cases k with
   | zero => simp
   | succ k => simp [coeff_one]
 | succ s ih =>
   rw [pow_succ,mul_add,mul_one,coeff_add]
   cases k with
   | zero => simp [ih 0]
   | succ k =>
     rw [coeff_mul_X,ih k,ih (k + 1)]
     norm_cast
lemma poly_eq_sum_range_of_natDegree_lt {p : Polynomial ℤ} {n : ℕ} (hp : p.natDegree < n) :
   p = ∑ s ∈ 𝒞 n, C (p.coeff s) * X ^ s := by
 ext k
 rw [finsetSum_coeff]
 simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
 by_cases hk : k < n
 . rw [𝒦 k]
   . simp
   . intro b _ hbk; simp [Ne.symm hbk]
   . intro hmem; exact False.elim (hmem (𝒡.mpr hk))
 . rw [𝒬]
   . exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (not_lt.mp hk))
   . intro b hb
     have hbn : b < n := 𝒡.mp hb
     have hne : k ≠ b := by omega
     simp [hne]
lemma sum_comp_poly {α : Type*} (S : Finset α) (f : α -> Polynomial ℤ) (g : Polynomial ℤ) :
   (∑ a ∈ S, f a).comp g = ∑ a ∈ S, (f a).comp g := by
 classical
 induction S using 𝔮 with
 | empty => simp
 | insert a S ha ih => rw [𝕒 ha,𝕒 ha,add_comp,ih]
lemma C_mat_eq_sum_Q_u {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n) (k : Fin n) :
   C_mat n μ k = ∑ s : Fin n, (Q_u μ).coeff s.val * (𝒜 s.val k.val : ℤ) := by
 have hC : C_mat n μ k = ((Q_u μ).comp (X + 1)).coeff k.val := by
   rw [Q_u_comp_X_add_one,coeff_smul,smul_eq_mul]
   rfl
 rw [hC]
 conv_lhs => rw [poly_eq_sum_range_of_natDegree_lt (natDegree_Q_u_lt hn μ)]
 rw [sum_comp_poly,finsetSum_coeff]
 rw [<- Fin.sum_univ_eq_sum_range]
 apply 𝒠 rfl
 intro s _
 rw [mul_comp,C_comp,pow_comp,X_comp, coeff_C_mul,coeff_X_add_one_pow]
lemma gScale_dvd_factorial {n s : ℕ} (hs : s < n) :
   s.factorial * Nat.gcd (s + 1) n ∣ n.factorial := by
 have h1 : s.factorial * Nat.gcd (s + 1) n ∣ s.factorial * (s + 1) := mul_dvd_mul_left _ (𝔗 (s + 1) n)
 have h2 : s.factorial * (s + 1) = (s + 1).factorial := by rw [𝓢,mul_comm]
 rw [h2] at h1
 exact h1.trans (𝓋 (𝔺 hs))
lemma gScale_mul_eq_factorial {n s : ℕ} (hs : s < n) :
   gScale n s * (s.factorial * Nat.gcd (s + 1) n) = n.factorial := 𝔟 (gScale_dvd_factorial hs)
lemma gScale_pos {n s : ℕ} (hs : s < n) : 0 < gScale n s := by
 have hmul := gScale_mul_eq_factorial hs
 have hpos : 0 < n.factorial := 𝓆 n
 by_contra h0
 have hge : gScale n s = 0 := by omega
 rw [hge,zero_mul] at hmul
 omega
lemma det_B₂_mat_eq_prod (n : ℕ) :
   (B₂_mat n).det = ∏ s : Fin n, (gScale n s.val : ℤ) := by
 rw [Matrix.det_apply]
 rw [𝒦 (1 : Equiv.Perm (Fin n))]
 . simp [B₂_mat]
 . intro σ _ hσ
   have hex : ∃ i : Fin n, (σ i).val < i.val := by
     by_contra hall
     push Not at hall
     have hsum : ∑ i : Fin n, i.val = ∑ i : Fin n, (σ i).val := (Equiv.sum_comp σ (fun i : Fin n => i.val)).symm
     have heq : ∀ i : Fin n, i.val = (σ i).val := by
       intro i
       by_contra hne
       have hlt : i.val < (σ i).val := lt_of_le_of_ne (hall i) hne
       have hsum_lt : ∑ j : Fin n, j.val < ∑ j : Fin n, (σ j).val := Finset.sum_lt_sum (fun j _ => hall j) ⟨i, 𝒣 i, hlt⟩
       omega
     apply hσ
     ext i
     exact (heq i).symm
   obtain ⟨i, hi⟩ := hex
   have hzero : B₂_mat n (σ i) i = 0 := by simp [B₂_mat,𝓨 hi]
   have hprod : ∏ j : Fin n, B₂_mat n (σ j) j = 0 := Finset.prod_eq_zero (𝒣               i) hzero
   rw [hprod,smul_zero]
 . intro h1; exact False.elim (h1 (𝒣 1))
lemma det_B₂_mat_ne_zero (n : ℕ) : (B₂_mat n).det ≠ 0 := by
 rw [det_B₂_mat_eq_prod]
 apply Finset.prod_ne_zero_iff.mpr
 intro s _
 exact 𝔌.mpr (𝔓 (gScale_pos s.isLt))
lemma multiset_filter_replicate_one_two_le (m : ℕ) :
   (𝓉 m 1).filter (2 <= ·) = 0 := by
 induction m with
 | zero => simp
 | succ m ih => simp [𝖎,ih]
lemma finset_union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
   (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
 have hu : s ∪ t = s.disjUnion t h := by ext x; simp
 rw [hu]; rfl
lemma partition_parts_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
   σ.partition.parts = σ.cycleType + 𝓉 (n - σ.support.card) 1 := by
 simp [Equiv.Perm.partition]
lemma mem_conjClass_iff_cycleType {n : ℕ} {μ : 𝒢 n} {σ : Equiv.Perm (Fin n)} :
   σ ∈ conjClass μ ↔ σ.cycleType = μ.parts.filter (2 <= ·) := by
 unfold conjClass
 simp only [𝒝,𝒣,true_and]
 rw [partition_parts_eq]
 constructor
 . intro h
   have hf := congrArg (𝕚 (2 <= ·)) h
   rw [𝕁] at hf
   have h1 : σ.cycleType.filter (2 <= ·) = σ.cycleType := by
     apply 𝔳.mpr
     intro a ha
     exact Equiv.Perm.two_le_of_mem_cycleType ha
   have h2 : (𝓉 (n - σ.support.card) 1).filter (2 <= ·) = 0 := multiset_filter_replicate_one_two_le _
   rw [h1,h2,add_zero] at hf
   exact hf
 . intro h
   have hsplit : μ.parts.filter (2 <= ·) + μ.parts.filter (fun a => ¬ 2 <= a) = μ.parts := Multiset.filter_add_not (2 <= ·) μ.parts
   have hones : μ.parts.filter (fun a => ¬ 2 <= a) = 𝓉 (μ.parts.filter (fun a => ¬ 2 <= a)).card 1 := by
     rw [Multiset.eq_replicate]
     refine ⟨rfl, ?_⟩
     intro b hb
     rw [Multiset.mem_filter] at hb
     have hpos : 0 < b := μ.parts_pos hb.1
     omega
   have hsum := congrArg Multiset.sum hsplit
   rw [μ.parts_sum,ē,<- h,Equiv.Perm.sum_cycleType,hones, Multiset.sum_replicate,smul_eq_mul,mul_one] at hsum
   have hcard : (μ.parts.filter (fun a => ¬ 2 <= a)).card = n - σ.support.card := by omega
   rw [<- h,hones,hcard] at hsplit
   exact hsplit
lemma mem_conjClass_conj {n : ℕ} {μ : 𝒢 n} {σ g : Equiv.Perm (Fin n)} :
   g * σ * g⁻¹ ∈ conjClass μ ↔ σ ∈ conjClass μ := by
 rw [mem_conjClass_iff_cycleType,mem_conjClass_iff_cycleType]
 have hconj : IsConj σ (g * σ * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
 rw [<- Equiv.Perm.isConj_iff_cycleType_eq.mp hconj]
section HitsAndAction
open scoped Classical
def HitsC {n : ℕ} (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) : Prop := ∀ x : Fin n, ∃ m : ℕ, (π ^ m) x ∈ T
noncomputable def permOrbits {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) := (π.cycleFactorsFinset.image Equiv.Perm.support) ∪
   ((𝒧 \ π.support).image fun x => ({x} : Finset (Fin n)))
lemma permOrbits_disjoint_parts {n : ℕ} (π : Equiv.Perm (Fin n)) :
   Disjoint (π.cycleFactorsFinset.image Equiv.Perm.support)
     ((𝒧 \ π.support).image fun x => ({x} : Finset (Fin n))) := by
 rw [𝒯]
 intro O hO1 hO2
 rcases 𝒩.mp hO1 with ⟨c, hc, rfl⟩
 rcases 𝒩.mp hO2 with ⟨x, _, hx⟩
 have h2 : 2 <= c.support.card := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
 have h1 : c.support.card = 1 := by rw [<- hx,𝓼]
 omega
lemma cycleFactorsFinset_support_injOn {n : ℕ} (π : Equiv.Perm (Fin n)) :
   į Equiv.Perm.support (π.cycleFactorsFinset : Set (Equiv.Perm (Fin n))) := by
 intro c₁ hc₁ c₂ hc₂ heq
 by_contra hne
 have hdisj : c₁.Disjoint c₂ := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hne
 have hpos : 0 < c₁.support.card := lt_of_lt_of_le (by omega) (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.two_le_card_support
 obtain ⟨x, hx⟩ := 𝕞.mp hpos
 have hx1 : c₁ x ≠ x := Equiv.Perm.mem_support.mp hx
 have hx2 : c₂ x ≠ x := Equiv.Perm.mem_support.mp (heq ▸ hx)
 rcases hdisj x with h | h
 . exact hx1 h
 . exact hx2 h
lemma permOrbits_pairwiseDisjoint {n : ℕ} (π : Equiv.Perm (Fin n)) :
   (permOrbits π : Set (Finset (Fin n))).PairwiseDisjoint id := by
 intro O₁ hO₁ O₂ hO₂ hne
 change Disjoint O₁ O₂
 rw [𝕫,permOrbits,𝓊] at hO₁ hO₂
 rcases hO₁ with h1 | h1 <;> rcases hO₂ with h2 | h2
 . rcases 𝒩.mp h1 with ⟨c₁, hc₁, rfl⟩
   rcases 𝒩.mp h2 with ⟨c₂, hc₂, rfl⟩
   have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
   have hdisj : c₁.Disjoint c₂ := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hcne
   rw [𝒯]
   intro x hx1 hx2
   rcases hdisj x with h | h
   . exact (Equiv.Perm.mem_support.mp hx1) h
   . exact (Equiv.Perm.mem_support.mp hx2) h
 . rcases 𝒩.mp h1 with ⟨c, hc, rfl⟩
   rcases 𝒩.mp h2 with ⟨x, hx, rfl⟩
   rw [Finset.disjoint_singleton_right]
   intro hmem
   have hsub : c.support ⊆ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc
   exact (𝒥.mp hx).2 (hsub hmem)
 . rcases 𝒩.mp h1 with ⟨x, hx, rfl⟩
   rcases 𝒩.mp h2 with ⟨c, hc, rfl⟩
   rw [Finset.disjoint_singleton_left]
   intro hmem
   have hsub : c.support ⊆ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc
   exact (𝒥.mp hx).2 (hsub hmem)
 . rcases 𝒩.mp h1 with ⟨x, _, rfl⟩
   rcases 𝒩.mp h2 with ⟨y, _, rfl⟩
   have hxy : x ≠ y := fun h => hne (by rw [h])
   simp [hxy]
lemma cycleFactorsFinset_biUnion_support {n : ℕ} (π : Equiv.Perm (Fin n)) :
   π.cycleFactorsFinset.biUnion Equiv.Perm.support = π.support := by
 apply 𝓰
 . intro x hx
   rcases 𝔙.mp hx with ⟨c, hc, hxc⟩
   exact Equiv.Perm.mem_cycleFactorsFinset_support_le hc hxc
 . have hpair : (π.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
       Equiv.Perm.support := by
     intro c₁ hc₁ c₂ hc₂ hne
     change Disjoint c₁.support c₂.support
     have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hne
     rw [𝒯]
     intro x hx1 hx2
     rcases hdisj x with h | h
     . exact (Equiv.Perm.mem_support.mp hx1) h
     . exact (Equiv.Perm.mem_support.mp hx2) h
   rw [Ē hpair]
   have hsum : ∑ c ∈ π.cycleFactorsFinset, c.support.card = π.cycleType.sum := by
     rw [Equiv.Perm.cycleType_def]
     rfl
   rw [hsum,Equiv.Perm.sum_cycleType]
lemma permOrbits_biUnion_eq_univ {n : ℕ} (π : Equiv.Perm (Fin n)) :
   (permOrbits π).biUnion id = 𝒧 := by
 ext x
 simp only [𝔙,id_eq,𝒣,iff_true]
 by_cases hx : x ∈ π.support
 . rw [<- cycleFactorsFinset_biUnion_support π] at hx
   rcases 𝔙.mp hx with ⟨c, hc, hxc⟩
   exact ⟨c.support, 𝓱 _ (𝓇 _ hc), hxc⟩
 . refine ⟨{x}, 𝓴 _ ?_, 𝒭 x⟩
   exact 𝓇 _ (𝒥.mpr ⟨𝒣 x, hx⟩)
lemma permOrbits_card_multiset {n : ℕ} (π : Equiv.Perm (Fin n)) :
   (permOrbits π).val.map 𝕏 = π.partition.parts := by
 unfold permOrbits
 rw [finset_union_val_of_disjoint (permOrbits_disjoint_parts π),𝕔, partition_parts_eq]
 congr 1
 . have hval : (π.cycleFactorsFinset.image Equiv.Perm.support).val = π.cycleFactorsFinset.val.map Equiv.Perm.support := by
     rw [𝔎 (cycleFactorsFinset_support_injOn π)]
   rw [hval,𝓣,Equiv.Perm.cycleType_def]
 . have hinj : į (fun x : Fin n => ({x} : Finset (Fin n)))
       ((𝒧 \ π.support : Finset (Fin n)) : Set (Fin n)) := by
     intro x _ y _ hxy
     exact 𝖍 hxy
   rw [𝔎 hinj,𝓣]
   have hfun : (𝕏 ∘ fun x : Fin n => ({x} : Finset (Fin n))) = fun _ => 1 := by funext x; simp
   rw [hfun,ć]
   congr 1
   have hcard : (𝒧 \ π.support).card = n - π.support.card := by
     have hu : (𝒧 \ π.support) ∪ π.support = 𝒧 := 𝖈 (𝔴 _)
     have hd : Disjoint (𝒧 \ π.support) π.support := disjoint_sdiff_self_left
     have hc := congrArg 𝕏 hu
     rw [𝒾 hd,𝓙,𝒷] at hc
     omega
   exact hcard
lemma cycle_pow_eq_and_mem_support {n : ℕ} {π c : Equiv.Perm (Fin n)}
   (hc : c ∈ π.cycleFactorsFinset) {x : Fin n} (hx : x ∈ c.support) :
   ∀ m : ℕ, (π ^ m) x = (c ^ m) x /\ (c ^ m) x ∈ c.support := by
 have hagree : ∀ a ∈ c.support, c a = π a := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
 intro m
 induction m with
 | zero => simp [hx]
 | succ m ih =>
   rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply,ih.1]
   have heq : π ((c ^ m) x) = c ((c ^ m) x) := (hagree _ ih.2).symm
   refine ⟨heq, ?_⟩
   rw [Equiv.Perm.mem_support]
   intro hfix
   have hfix' : c ((c ^ m) x) = (c ^ m) x := c.injective hfix
   exact (Equiv.Perm.mem_support.mp ih.2) hfix'
lemma sc_ex_pow {n : ℕ} {c : Equiv.Perm (Fin n)} {x y : Fin n}
   (h : c.SameCycle x y) : ∃ m : ℕ, (c ^ m) x = y := by
 rcases h with ⟨k, rfl⟩
 cases k with
 | ofNat m => exact ⟨m, by simp⟩
 | negSucc a =>
   let d := orderOf c
   have hd : 1 <= d := orderOf_pos c
   let m := (a + 1) * d - (a + 1)
   have hmd : m + (a + 1) = (a + 1) * d := 𝓮 (Nat.le_mul_of_pos_right (a + 1) hd)
   have hmul : c ^ m * c ^ (a + 1) = 1 := by rw [<- pow_add,hmd,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
   have hpow : c ^ Int.negSucc a = c ^ m := by rw [zpow_negSucc,(eq_inv_of_mul_eq_one_left hmul).symm]
   exact ⟨m, by rw [hpow]⟩
lemma hitsAllCycles_iff_forall_orbit {n : ℕ} (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
   HitsC π T ↔ ∀ O ∈ permOrbits π, (T ∩ O).Nonempty := by
 constructor
 . intro hhit O hO
   rw [permOrbits,𝓊] at hO
   rcases hO with hO | hO
   . rcases 𝒩.mp hO with ⟨c, hc, rfl⟩
     have hpos : 0 < c.support.card := lt_of_lt_of_le (by omega)
         (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
     obtain ⟨x, hx⟩ := 𝕞.mp hpos
     obtain ⟨m, hm⟩ := hhit x
     have hcm := cycle_pow_eq_and_mem_support hc hx m
     exact ⟨(π ^ m) x, 𝔈.mpr ⟨hm, hcm.1 ▸ hcm.2⟩⟩
   . rcases 𝒩.mp hO with ⟨x, hx, rfl⟩
     have hfix : π x = x := by
       by_contra hne
       exact (𝒥.mp hx).2 (Equiv.Perm.mem_support.mpr hne)
     have hpow : ∀ m : ℕ, (π ^ m) x = x := by
       intro m
       induction m with
       | zero => simp
       | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hfix]
     obtain ⟨m, hm⟩ := hhit x
     rw [hpow m] at hm
     exact ⟨x, 𝔈.mpr ⟨hm, 𝒭 x⟩⟩
 . intro hall x
   have hxU : x ∈ (permOrbits π).biUnion id := by rw [permOrbits_biUnion_eq_univ]; exact 𝒣 x
   rcases 𝔙.mp hxU with ⟨O, hO, hxO⟩
   obtain ⟨y, hy⟩ := hall O hO
   rcases 𝔈.mp hy with ⟨hyT, hyO⟩
   rw [permOrbits,𝓊] at hO
   rcases hO with hO | hO
   . rcases 𝒩.mp hO with ⟨c, hc, rfl⟩
     have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
     have hsame : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.mp hxO) (Equiv.Perm.mem_support.mp hyO)
     obtain ⟨m, hm⟩ := sc_ex_pow hsame
     refine ⟨m, ?_⟩
     rw [(cycle_pow_eq_and_mem_support hc hxO m).1,hm]
     exact hyT
   . rcases 𝒩.mp hO with ⟨z, _, rfl⟩
     dsimp at hxO
     rw [𝒳] at hxO hyO
     subst hxO; subst hyO
     exact ⟨0, by simpa using hyT⟩
lemma sum_powerset_poly {α : Type*} [DecidableEq α] (O : Finset α) (y : Polynomial ℤ) :
   ∑ U ∈ O.powerset, y ^ U.card = (1 + y) ^ O.card := by
 induction O using 𝔮 with
 | empty => simp
 | insert a O ha ih =>
   rw [Finset.powerset_insert,Finset.sum_union,𝔝 ha,pow_succ, <- ih]
   . have hinj : į (insert a) (O.powerset : Set (Finset α)) := by
       intro U₁ hU₁ U₂ hU₂ heq
       have ha1 : a ∉ U₁ := fun h => ha (𝒵.mp hU₁ h)
       have ha2 : a ∉ U₂ := fun h => ha (𝒵.mp hU₂ h)
       have := congrArg (fun S => S.erase a) heq
       simpa [𝓵 ha1,𝓵 ha2] using this
     rw [Finset.sum_image hinj]
     have hsum2 : ∑ U ∈ O.powerset, y ^ (insert a U).card = (∑ U ∈ O.powerset, y ^ U.card) * y := by
       rw [𝔊]
       apply 𝒠 rfl
       intro U hU
       have haU : a ∉ U := fun h => ha (𝒵.mp hU h)
       rw [𝔝 haU,pow_succ]
     rw [hsum2]
     ring
   . rw [𝒯]
     intro U hU1 hU2
     rcases 𝒩.mp hU2 with ⟨V, _, rfl⟩
     exact ha (𝒵.mp hU1 (𝓂 a V))
lemma sum_powerset_nonempty_neg_X {α : Type*} [DecidableEq α] (O : Finset α) :
   ∑ U ∈ O.powerset.filter 𝔜, (-X : Polynomial ℤ) ^ U.card = -((1 : Polynomial ℤ) - (1 - X) ^ O.card) := by
 have hsplit : O.powerset = insert ∅ (O.powerset.filter 𝔜) := by
   ext U
   simp only [𝓁,𝒝,𝒵]
   by_cases hU : U = ∅
   . subst hU; simp
   . simp [hU,𝖉]
 have hnotmem : (∅ : Finset α) ∉ O.powerset.filter 𝔜 := by simp
 have htot := sum_powerset_poly O (-X)
 conv_lhs at htot => rw [hsplit,𝕒 hnotmem]
 simp only [𝕺,pow_zero] at htot
 have h1sub : (1 : Polynomial ℤ) + -X = 1 - X := by ring
 rw [h1sub] at htot
 calc
   ∑ U ∈ O.powerset.filter 𝔜, (-X : Polynomial ℤ) ^ U.card
       = (1 + ∑ U ∈ O.powerset.filter 𝔜, (-X : Polynomial ℤ) ^ U.card) - 1 := by
     ring
   _ = (1 - X) ^ O.card - 1 := by rw [htot]
   _ = -((1 : Polynomial ℤ) - (1 - X) ^ O.card) := by ring
lemma prod_osu_sum {α : Type*} [DecidableEq α]
   (S : Finset (Finset α)) (hS : (S : Set (Finset α)).PairwiseDisjoint id) :
   ∏ O ∈ S, ((1 : Polynomial ℤ) - (1 - X) ^ O.card) = (-1 : Polynomial ℤ) ^ S.card * ∑ T ∈ (S.biUnion id).powerset.filter (fun T => ∀ O ∈ S, (T ∩ O).Nonempty), (-X : Polynomial ℤ) ^ T.card := by
 induction S using 𝔮 with
 | empty => simp
 | insert O S hOS ih =>
   have hS' : (S : Set (Finset α)).PairwiseDisjoint id := hS.subset (by intro x hx; exact 𝕫.mpr (𝓜 hx))
   have hdisjO : Disjoint O (S.biUnion id) := by
     rw [𝖃]
     intro O' hO'
     exact hS (𝕫.mpr (𝓂 O S))
       (𝕫.mpr (𝓜 hO'))
       (fun h => hOS (h ▸ hO'))
   rw [Ė hOS,ih hS',𝔝 hOS]
   let A := O.powerset.filter 𝔜
   let B := (S.biUnion id).powerset.filter (fun T => ∀ O' ∈ S, (T ∩ O').Nonempty)
   let C := ((insert O S).biUnion id).powerset.filter
     (fun T => ∀ O' ∈ insert O S, (T ∩ O').Nonempty)
   have hsumC : ∑ T ∈ C, (-X : Polynomial ℤ) ^ T.card = (∑ U ∈ A, (-X : Polynomial ℤ) ^ U.card) * (∑ T' ∈ B, (-X : Polynomial ℤ) ^ T'.card) := by
     rw [Finset.sum_mul_sum,<- 𝕱]
     symm
     refine 𝕪 (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
     . intro p hp
       rcases 𝒲.mp hp with ⟨h1, h2⟩
       rcases 𝒝.mp h1 with ⟨h1sub, h1ne⟩
       rcases 𝒝.mp h2 with ⟨h2sub, h2all⟩
       rw [𝒵] at h1sub h2sub
       refine 𝒝.mpr ⟨𝒵.mpr ?_, ?_⟩
       . rw [𝕢]
         exact 𝖐 h1sub h2sub
       . intro O' hO'
         rcases 𝓁.mp hO' with rfl | hO'S
         . exact h1ne.mono (Finset.subset_inter (Finset.subset_union_left) h1sub)
         . exact (h2all O' hO'S).mono (Finset.inter_subset_inter_right Finset.subset_union_right)
     . intro p₁ hp₁ p₂ hp₂ heq
       rcases 𝒲.mp hp₁ with ⟨h1₁, h2₁⟩
       rcases 𝒲.mp hp₂ with ⟨h1₂, h2₂⟩
       have h1₁sub : p₁.1 ⊆ O := 𝒵.mp (𝒝.mp h1₁).1
       have h2₁sub : p₁.2 ⊆ S.biUnion id := 𝒵.mp (𝒝.mp h2₁).1
       have h1₂sub : p₂.1 ⊆ O := 𝒵.mp (𝒝.mp h1₂).1
       have h2₂sub : p₂.2 ⊆ S.biUnion id := 𝒵.mp (𝒝.mp h2₂).1
       have hfst : p₁.1 = p₂.1 := by
         have := congrArg (fun X => X ∩ O) heq
         have d1 : Disjoint p₁.2 O := Disjoint.mono h2₁sub (le_refl O) hdisjO.symm
         have d2 : Disjoint p₂.2 O := Disjoint.mono h2₂sub (le_refl O) hdisjO.symm
         simpa [𝕻,𝔑.mpr h1₁sub, 𝔑.mpr h1₂sub,𝔋.mp d1, 𝔋.mp d2] using this
       have hsnd : p₁.2 = p₂.2 := by
         have := congrArg (fun X => X ∩ S.biUnion id) heq
         have d1 : Disjoint p₁.1 (S.biUnion id) := Disjoint.mono h1₁sub (le_refl _) hdisjO
         have d2 : Disjoint p₂.1 (S.biUnion id) := Disjoint.mono h1₂sub (le_refl _) hdisjO
         simpa [𝕻,𝔑.mpr h2₁sub, 𝔑.mpr h2₂sub,𝔋.mp d1, 𝔋.mp d2] using this
       exact Prod.ext hfst hsnd
     . intro T hT
       rcases 𝒝.mp hT with ⟨hTsub, hTall⟩
       rw [𝒵,𝕢] at hTsub
       refine ⟨(T ∩ O, T ∩ S.biUnion id), ?_, ?_⟩
       . refine 𝒲.mpr ⟨?_, ?_⟩
         . exact 𝒝.mpr
             ⟨𝒵.mpr 𝔬, hTall O (𝓂 O S)⟩
         . refine 𝒝.mpr ⟨𝒵.mpr 𝔬, ?_⟩
           intro O' hO'
           have hO'sub : O' ⊆ S.biUnion id := Finset.subset_biUnion_of_mem id hO'
           have heqI : (T ∩ S.biUnion id) ∩ O' = T ∩ O' := by rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hO'sub]
           rw [heqI]
           exact hTall O' (𝓜 hO')
       . rw [<- Finset.inter_union_distrib_left]
         exact 𝔑.mpr hTsub
     . intro p hp
       rcases 𝒲.mp hp with ⟨h1, h2⟩
       have h1sub : p.1 ⊆ O := 𝒵.mp (𝒝.mp h1).1
       have h2sub : p.2 ⊆ S.biUnion id := 𝒵.mp (𝒝.mp h2).1
       have hd : Disjoint p.1 p.2 := Disjoint.mono h1sub h2sub hdisjO
       rw [𝒾 hd,pow_add]
   change ((1 : Polynomial ℤ) - (1 - X) ^ O.card) * ((-1 : Polynomial ℤ) ^ S.card * ∑ T' ∈ B, (-X : Polynomial ℤ) ^ T'.card) = (-1 : Polynomial ℤ) ^ (S.card + 1) * ∑ T ∈ C, (-X : Polynomial ℤ) ^ T.card
   rw [hsumC,sum_powerset_nonempty_neg_X O]
   ring
lemma coeff_neg_X_pow (m k : ℕ) :
   ((-X : Polynomial ℤ) ^ m).coeff k = if m = k then (-1 : ℤ) ^ k else 0 := by
 have h : (-X : Polynomial ℤ) ^ m = C ((-1 : ℤ) ^ m) * X ^ m := by
   rw [neg_eq_neg_one_mul,mul_pow]
   simp
 rw [h,coeff_C_mul,coeff_X_pow]
 by_cases hmk : m = k
 . subst hmk; simp
 . simp [hmk,Ne.symm hmk]
lemma prod_osu_hits {n : ℕ} {μ : 𝒢 n}
   {π : Equiv.Perm (Fin n)} (hπ : π ∈ conjClass μ) (k : ℕ) :
   ((μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff k = (-1 : ℤ) ^ (μ.parts.card + k) * ((𝒧.filter fun T : Finset (Fin n) => T.card = k /\ HitsC π T).card : ℤ) := by
 have hparts : (permOrbits π).val.map 𝕏 = μ.parts := by
   rw [permOrbits_card_multiset]
   exact (𝒝.mp hπ).2
 have hcard : (permOrbits π).card = μ.parts.card := by
   have := congrArg Multiset.card hparts
   simpa using this
 have hprod : (μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod = ∏ O ∈ permOrbits π, ((1 : Polynomial ℤ) - (1 - X) ^ O.card) := by
   rw [<- hparts,𝓣]
   rfl
 rw [hprod,prod_osu_sum (permOrbits π) (permOrbits_pairwiseDisjoint π), permOrbits_biUnion_eq_univ,Ď,hcard]
 have hsign : (-1 : Polynomial ℤ) ^ μ.parts.card = C ((-1 : ℤ) ^ μ.parts.card) := by simp
 rw [hsign,coeff_C_mul,finsetSum_coeff]
 simp_rw [coeff_neg_X_pow]
 rw [Finset.sum_ite,𝔥,add_zero,𝓃,nsmul_eq_mul]
 have hfilt : ∀ {inst1 : DecidablePred fun T : Finset (Fin n) =>
     ∀ O ∈ permOrbits π, (T ∩ O).Nonempty}
     {inst2 : DecidablePred fun T : Finset (Fin n) => T.card = k},
     (@ĳ _ (fun T => T.card = k) inst2
       (@ĳ _ (fun T => ∀ O ∈ permOrbits π, (T ∩ O).Nonempty) inst1 𝒧)).card =
     (𝒧.filter fun T : Finset (Fin n) => T.card = k /\ HitsC π T).card := by
   intro inst1 inst2
   congr 1
   ext T
   simp only [𝒝,𝒣,true_and]
   rw [hitsAllCycles_iff_forall_orbit]
   tauto
 rw [hfilt,pow_add]
 ring
lemma exists_perm_map_finset {n : ℕ} {T₀ T : Finset (Fin n)} (hcard : T₀.card = T.card) :
   ∃ g : Equiv.Perm (Fin n), ∀ x : Fin n, g x ∈ T ↔ x ∈ T₀ := by
 have hc1 : 𝒪 {x : Fin n // x ∈ T₀} = 𝒪 {x : Fin n // x ∈ T} := by simpa [𝓭] using hcard
 have hc2 : 𝒪            {x : Fin n // x ∉ T₀} = 𝒪            {x : Fin n // x ∉ T} := by simp only [𝔧                         ,𝓭               ,hcard]
 let e1 : {x : Fin n // x ∈ T₀} ≃ {x : Fin n // x ∈ T} := 𝔷                     hc1
 let e2 : {x : Fin n // x ∉ T₀} ≃ {x : Fin n // x ∉ T} := 𝔷                     hc2
 let g : Equiv.Perm (Fin n) := (Equiv.sumCompl (· ∈ T₀)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
 refine ⟨g, fun x => ?_⟩
 by_cases hx : x ∈ T₀
 . have hg : g x = (e1 ⟨x, hx⟩).1 := by
     simp [g,Equiv.sumCompl_symm_apply_of_pos hx]
   rw [hg]
   exact ⟨fun _ => hx, fun _ => (e1 ⟨x, hx⟩).2⟩
 . have hg : g x = (e2 ⟨x, hx⟩).1 := by
     simp [g,Equiv.sumCompl_symm_apply_of_neg hx]
   rw [hg]
   exact ⟨fun h => False.elim ((e2 ⟨x, hx⟩).2 h), fun h => False.elim (hx h)⟩
lemma hits_conj {n : ℕ} {π g : Equiv.Perm (Fin n)} {T₀ T : Finset (Fin n)}
   (hg : ∀ x : Fin n, g x ∈ T ↔ x ∈ T₀) :
   HitsC (g * π * g⁻¹) T ↔ HitsC π T₀ := by
 constructor
 . intro h x
   obtain ⟨m, hm⟩ := h (g x)
   refine ⟨m, ?_⟩
   have hpow : (g * π * g⁻¹) ^ m = g * π ^ m * g⁻¹ := conj_pow
   have hmul : (g * π ^ m * g⁻¹) (g x) = g ((π ^ m) x) := by
     have h1 : (g * π ^ m * g⁻¹) * g = g * π ^ m := by group
     have h2 := congrArg (fun q : Equiv.Perm (Fin n) => q x) h1
     simp only [Equiv.Perm.mul_apply] at h2
     exact h2
   rw [hpow,hmul] at hm
   exact (hg _).mp hm
 . intro h y
   obtain ⟨m, hm⟩ := h (g⁻¹ y)
   refine ⟨m, ?_⟩
   rw [conj_pow,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
   exact (hg _).mpr hm
def prefS (n k : ℕ) : Finset (Fin n) := 𝒧.filter fun i : Fin n => i.val < k
lemma card_prefixFinset {n k : ℕ} (hk : k <= n) : (prefS n k).card = k := by
 unfold prefS
 have hbij : (𝒧.filter fun i : Fin n => i.val < k) = (𝒧 : Finset (Fin k)).image (fun j : Fin k => ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
   ext i
   simp only [𝒝,𝒣,true_and,𝒩]
   constructor
   . intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
   . rintro ⟨j, rfl⟩; exact j.isLt
 rw [hbij,𝒽]
 . simp
 . intro j₁ j₂ h; exact Fin.ext (by simpa using congrArg Fin.val h)
lemma card_hitsAllCycles_eq {n k : ℕ} (hk : k <= n) (μ : 𝒢 n)
   {T : Finset (Fin n)} (hT : T.card = k) :
   ((conjClass μ).filter fun π => HitsC π T).card = ((conjClass μ).filter fun π => HitsC π (prefS n k)).card := by
 classical
 have hcard : (prefS n k).card = T.card := by rw [card_prefixFinset hk,hT]
 obtain ⟨g, hg⟩ := exists_perm_map_finset hcard
 symm
 refine 𝓷 (fun π _ => g * π * g⁻¹) ?_ ?_ ?_
 . intro π hπ
   rcases 𝒝.mp hπ with ⟨hμ, hhit⟩
   exact 𝒝.mpr
     ⟨mem_conjClass_conj.mpr hμ, (hits_conj hg).mpr hhit⟩
 . intro π₁ _ π₂ _ heq
   have h1 := congrArg (fun x => g⁻¹ * x * g) heq
   simpa [mul_assoc] using h1
 . intro π hπ
   rcases 𝒝.mp hπ with ⟨hμ, hhit⟩
   refine ⟨g⁻¹ * π * g, 𝒝.mpr ⟨?_, ?_⟩, by group⟩
   . have h1 : g * (g⁻¹ * π * g) * g⁻¹ = π := by group
     exact mem_conjClass_conj.mp (h1.symm ▸ hμ)
   . have h1 : g * (g⁻¹ * π * g) * g⁻¹ = π := by group
     exact (hits_conj hg).mp (h1.symm ▸ hhit)
lemma Qu_abs_ch {n : ℕ} (hn : 1 <= n) (μ : 𝒢             n)
   (s : ℕ) (hs : s < n) :
   ((Q_u μ).coeff s).natAbs = 𝒜 n (s + 1) * ((conjClass μ).filter fun π => HitsC π (prefS n (s + 1))).card := by
 classical
 have hk : s + 1 <= n := 𝔺 hs
 have hcoeff : (Q_u μ).coeff s = ((conjClass μ).card : ℤ) * ((μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff (s + 1) := by
   have h1 : (Q_u μ).coeff s = (X * Q_u μ).coeff (s + 1) := by rw [mul_comm,coeff_mul_X]
   rw [h1,X_mul_Q_u hn μ,coeff_smul,smul_eq_mul]
 have hsum_int :
     ((conjClass μ).card : ℤ) * ((μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff (s + 1) =
     (-1 : ℤ) ^ (μ.parts.card + (s + 1)) * (∑ π ∈ conjClass μ, ((𝒧.filter fun T : Finset (Fin n) => T.card = s + 1 /\ HitsC π T).card : ℤ)) := by
   rw [𝓍]
   have hconst : ((conjClass μ).card : ℤ) * ((μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff (s + 1) = ∑ _π ∈ conjClass μ, ((μ.parts.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff (s + 1) := by
     rw [𝓃,nsmul_eq_mul]
   rw [hconst]
   apply 𝒠 rfl
   intro π hπ
   exact prod_osu_hits hπ (s + 1)
 rw [hcoeff,hsum_int,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one, one_pow,one_mul]
 rw [<- Nat.cast_sum,ģ]
 have hswap :
     ∑ π ∈ conjClass μ, (𝒧.filter fun T : Finset (Fin n) => T.card = s + 1 /\ HitsC π T).card =
     ∑ T ∈ (𝒧 : Finset (Fin n)).powersetCard (s + 1), ((conjClass μ).filter fun π => HitsC π T).card := by
   simp_rw [Finset.card_filter]
   have hLHS : ∀ π ∈ conjClass μ, ∑ T : Finset (Fin n), (if T.card = s + 1 /\ HitsC π T then 1 else 0) = ∑ T ∈ (𝒧 : Finset (Fin n)).powersetCard (s + 1), (if HitsC π T then 1 else 0) := by
     intro π _
     symm
     calc
       ∑ T ∈ (𝒧 : Finset (Fin n)).powersetCard (s + 1), (if HitsC π T then 1 else 0)
           = ∑ T ∈ (𝒧 : Finset (Fin n)).powersetCard (s + 1), (if T.card = s + 1 /\ HitsC π T then 1 else 0) := by
         apply 𝒠 rfl
         intro T hT
         simp [(𝔖.mp hT).2]
       _ = ∑ T : Finset (Fin n), (if T.card = s + 1 /\ HitsC π T then 1 else 0) := by
         apply 𝕶 (𝔴 _)
         intro T _ hTnot
         have hTc : T.card ≠ s + 1 := fun hc => hTnot (𝔖.mpr ⟨𝔴 T, hc⟩)
         simp [hTc]
   rw [𝒠 rfl hLHS,𝔛]
 rw [hswap]
 have hconst2 :
     ∑ T ∈ (𝒧 : Finset (Fin n)).powersetCard (s + 1), ((conjClass μ).filter fun π => HitsC π T).card =
     ∑ _T ∈ (𝒧 : Finset (Fin n)).powersetCard (s + 1), ((conjClass μ).filter fun π => HitsC π (prefS n (s + 1))).card := by
   apply 𝒠 rfl
   intro T hT
   exact card_hitsAllCycles_eq hk μ (𝔖.mp hT).2
 rw [hconst2,𝓃,smul_eq_mul,𝖚,𝓙, 𝒷]
lemma card_orb_stab {G α : Type*} [Group G] [Fintype G] [Fintype α]
   [MulAction G α] (x : α) :
   𝒪 {y : α // ∃ g : G, g • x = y} * 𝒪 {h : G // h • x = x} = 𝒪 G := by
 let f : G -> {y : α // ∃ g : G, g • x = y} := fun g => ⟨g • x, g, rfl⟩
 have hfib := 𝒼 (Equiv.sigmaFiberEquiv f)
 rw [𝕆] at hfib
 rw [<- hfib]
 have hconst : ∀ y : {y : α // ∃ g : G, g • x = y}, 𝒪 {g : G // f g = y} = 𝒪 {h : G // h • x = x} := by
   intro y
   obtain ⟨g₀, hg₀⟩ := y.2
   refine 𝒼 ?_
   exact
     { toFun := fun ⟨g, hg⟩ => ⟨g₀⁻¹ * g, by
         have hg' : g • x = y.1 := congrArg Subtype.val hg
         rw [mul_smul,hg',<- hg₀,inv_smul_smul]⟩
       invFun := fun ⟨h, hh⟩ => ⟨g₀ * h, Subtype.ext (by
         change (g₀ * h) • x = y.1
         rw [mul_smul,hh,hg₀])⟩
       left_inv := fun ⟨g, _⟩ => Subtype.ext (by group)
       right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
 simp_rw [hconst,𝓃,𝓙,smul_eq_mul]
lemma card_orb_st {G α : Type*} [Group G] [Fintype G] [Fintype α]
   [MulAction G α] (x : α) :
   𝒪 {y : α // ∃ g : G, g • x = y} * 𝒪 (MulAction.stabilizer G x) = 𝒪 G := by
 have h := card_orb_stab (G := G) x
 have e : {h : G // h • x = x} ≃ ↥(MulAction.stabilizer G x) := ⟨fun a => ⟨a.1, a.2⟩, fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩
 rw [<- 𝒼 e]
 exact h
lemma dvd_card_st {G α : Type*} [Group G] [Fintype G] [Fintype α]
   [MulAction G α] {d : ℕ}
   (hd : ∀ x : α, d * Nat.card (MulAction.stabilizer G x) ∣ 𝒪 G) :
   d ∣ 𝒪 α := by
 classical
 let r : Setoid α :=
   { r := fun x y => ∃ g : G, g • x = y
     iseqv :=
       { refl := fun x => ⟨1, one_smul G x⟩
         symm := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [<- hg,inv_smul_smul]⟩
         trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ => ⟨g₂ * g₁, by rw [mul_smul,h1,h2]⟩ } }
 let q : α -> Quotient r := Quotient.mk r
 have hfib := 𝒼 (Equiv.sigmaFiberEquiv q)
 rw [𝕆] at hfib
 rw [<- hfib]
 apply Į
 intro c _
 induction c using Quotient.ind with
 | _ x =>
   have heq : 𝒪 {a : α // q a = Quotient.mk r x} = 𝒪 {y : α // ∃ g : G, g • x = y} := by
     refine 𝒼 ?_
     exact
       { toFun := fun ⟨a, ha⟩ => ⟨a, by
           have hrel : r.r a x := Quotient.exact ha
           exact r.iseqv.symm hrel⟩
         invFun := fun ⟨y, hy⟩ => ⟨y, Quotient.sound (r.iseqv.symm hy)⟩
         left_inv := fun ⟨_, _⟩ => rfl
         right_inv := fun ⟨_, _⟩ => rfl }
   rw [heq]
   have horb := card_orb_st (G := G) x
   have hpos : 0 < 𝒪 (MulAction.stabilizer G x) := Ĝ
   have hdx := hd x
   rw [𝔕] at hdx
   rcases hdx with ⟨m, hm⟩
   refine ⟨m, ?_⟩
   apply Ě hpos
   calc 𝒪 {y : α // ∃ g : G, g • x = y} * 𝒪 (MulAction.stabilizer G x)
       = 𝒪 G := horb
     _ = d * 𝒪 (MulAction.stabilizer G x) * m := hm
     _ = d * m * 𝒪 (MulAction.stabilizer G x) := by ring
lemma dvd_card_orb {G α : Type*} [Group G] [Fintype G] [Fintype α]
   [MulAction G α] {d : ℕ}
   (hd : ∀ x : α, d ∣ 𝒪 {y : α // ∃ g : G, g • x = y}) :
   d ∣ 𝒪 α := by
 classical
 let r : Setoid α :=
   { r := fun x y => ∃ g : G, g • x = y
     iseqv :=
       { refl := fun x => ⟨1, one_smul G x⟩
         symm := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [<- hg,inv_smul_smul]⟩
         trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ => ⟨g₂ * g₁, by rw [mul_smul,h1,h2]⟩ } }
 let q : α -> Quotient r := Quotient.mk r
 have hfib := 𝒼 (Equiv.sigmaFiberEquiv q)
 rw [𝕆] at hfib
 rw [<- hfib]
 apply Į
 intro c _
 let x := Quotient.out c
 have hcx : q x = c := Quotient.out_eq c
 have heq : 𝒪 {y : α // q y = c} = 𝒪 {y : α // ∃ g : G, g • x = y} := by
   refine 𝒼 ?_
   exact
     { toFun := fun ⟨y, hy⟩ => ⟨y, by
         have hxy : q x = q y := hcx.trans hy.symm
         exact Quotient.exact hxy⟩
       invFun := fun ⟨y, hy⟩ => ⟨y, (Quotient.sound hy).symm.trans hcx⟩
       left_inv := fun ⟨_, _⟩ => rfl
       right_inv := fun ⟨_, _⟩ => rfl }
 rw [heq]
 exact hd x
lemma mod_add_sub_cancel {L i a : ℕ} (hi : i < L) (ha : a < L) :
   ((i + a) % L + (L - a)) % L = i := by
 rw [𝓛]
 have h : i + a + (L - a) = i + L := by omega
 rw [h,𝓸,𝒰 hi]
lemma mod_sub_add_cancel {L i a : ℕ} (hi : i < L) (ha : a < L) :
   ((i + (L - a)) % L + a) % L = i := by
 rw [𝓛]
 have h : i + (L - a) + a = i + L := by omega
 rw [h,𝓸,𝒰 hi]
def pCyc {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) : Equiv.Perm (Fin n) where
 toFun i := if h : i.val < k then ⟨(i.val + 1 % k) % k, 𝕐 (𝒴 _ hk0) hkn⟩ else i
 invFun i := if h : i.val < k then ⟨(i.val + (k - 1 % k)) % k, 𝕐 (𝒴 _ hk0) hkn⟩ else i
 left_inv i := by
   by_cases h : i.val < k
   . have h1 : (i.val + 1 % k) % k < k := 𝒴 _ hk0
     simp only [h,↓reduceDIte,h1]
     exact Fin.ext (mod_add_sub_cancel h (𝒴 _ hk0))
   . simp [h]
 right_inv i := by
   by_cases h : i.val < k
   . have h1 : (i.val + (k - 1 % k)) % k < k := 𝒴 _ hk0
     simp only [h,↓reduceDIte,h1]
     exact Fin.ext (mod_sub_add_cancel h (𝒴 _ hk0))
   . simp [h]
lemma pc_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) {i : Fin n} (hi : i.val < k) :
   ((pCyc hk0 hkn) i).val = (i.val + 1) % k := by
 simp [pCyc,hi,𝔫]
lemma pc_ge {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) {i : Fin n} (hi : ¬ i.val < k) :
   (pCyc hk0 hkn) i = i := by
 simp [pCyc,hi]
lemma pc_pow_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) (r : ℕ)
   {i : Fin n} (hi : i.val < k) :
   (((pCyc hk0 hkn) ^ r) i).val = (i.val + r) % k := by
 induction r with
 | zero => simp [𝒰 hi]
 | succ r ih =>
   rw [pow_succ',Equiv.Perm.mul_apply]
   have hlt : (((pCyc hk0 hkn) ^ r) i).val < k := by rw [ih]; exact 𝒴 _ hk0
   rw [pc_lt hk0 hkn hlt,ih,𝓛,add_assoc]
lemma pc_pow_ge {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) (r : ℕ)
   {i : Fin n} (hi : ¬ i.val < k) :
   ((pCyc hk0 hkn) ^ r) i = i := by
 induction r with
 | zero => simp
 | succ r ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,pc_ge hk0 hkn hi]
lemma prefixCycle_pow_k {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) :
   (pCyc hk0 hkn) ^ k = 1 := by
 ext i
 by_cases hi : i.val < k
 . simp only [Equiv.Perm.one_apply]
   rw [pc_pow_lt hk0 hkn k hi,𝓸,𝒰 hi]
 . simp [pc_pow_ge hk0 hkn k hi]
lemma prefixCycle_pow_mod {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) (r : ℕ) :
   (pCyc hk0 hkn) ^ (r % k) = (pCyc hk0 hkn) ^ r := by
 conv_rhs => rw [<- 𝕩 r k]
 rw [pow_add,pow_mul,prefixCycle_pow_k hk0 hkn,one_pow,one_mul]
def embC {n : ℕ} (T : Finset (Fin n)) :
   Equiv.Perm {x : Fin n // x ∉ T} →* Equiv.Perm (Fin n) where
 toFun σ :=
   { toFun := fun x => if h : x ∉ T then (σ ⟨x, h⟩).1 else x
     invFun := fun x => if h : x ∉ T then (σ.symm ⟨x, h⟩).1 else x
     left_inv := fun x => by
       by_cases h : x ∉ T
       . simp [h,(σ ⟨x,h⟩).2]
       . simp [h]
     right_inv := fun x => by
       by_cases h : x ∉ T
       . simp [h,(σ.symm ⟨x,h⟩).2]
       . simp [h] }
 map_one' := by
   ext x
   change (if h : x ∉ T then ((1 : Equiv.Perm {x : Fin n // x ∉ T}) ⟨x, h⟩).1 else x).val = x.val
   split_ifs <;> rfl
 map_mul' := fun σ₁ σ₂ => by
   ext x
   by_cases h : x ∉ T
   . simp [h,(σ₂ ⟨x,h⟩).2]
   . have hxT : x ∈ T := not_not.mp h
     simp [hxT]
lemma emb_mem {n : ℕ} {T : Finset (Fin n)}
   (σ : Equiv.Perm {x : Fin n // x ∉ T}) {x : Fin n} (hx : x ∈ T) :
   embC T σ x = x := by
 have h : ¬ x ∉ T := not_not.mpr hx
 simp [embC,h]
lemma emb_nmem {n : ℕ} {T : Finset (Fin n)}
   (σ : Equiv.Perm {x : Fin n // x ∉ T}) {x : Fin n} (hx : x ∉ T) :
   embC T σ x = (σ ⟨x, hx⟩).1 := by
 simp [embC,hx]
lemma prefixCycle_comm_embedCompl {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) (r : ℕ)
   (σ : Equiv.Perm {x : Fin n // x ∉ prefS n k}) :
   (pCyc hk0 hkn) ^ r * embC (prefS n k) σ = embC (prefS n k) σ * (pCyc hk0 hkn) ^ r := by
 ext x
 simp only [Equiv.Perm.mul_apply]
 by_cases hx : x.val < k
 . have hxT : x ∈ prefS n k := by simp [prefS,hx]
   have hrx : (((pCyc hk0 hkn) ^ r) x).val < k := by rw [pc_pow_lt hk0 hkn r hx]; exact 𝒴          _ hk0
   have hrxT : ((pCyc hk0 hkn) ^ r) x ∈ prefS n k := by simp [prefS,hrx]
   rw [emb_mem σ hxT,emb_mem σ hrxT]
 . have hxT : x ∉ prefS n k := by simp [prefS,hx]
   have hσT : (σ ⟨x, hxT⟩).1 ∉ prefS n k := (σ ⟨x, hxT⟩).2
   have hσlt : ¬ (σ ⟨x, hxT⟩).1.val < k := by simpa [prefS] using hσT
   rw [emb_nmem σ hxT,pc_pow_ge hk0 hkn r hσlt, pc_pow_ge hk0 hkn r hx,emb_nmem σ hxT]
def actionHom {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) :
   Multiplicative (ZMod k) × Equiv.Perm {x : Fin n // x ∉ prefS n k} →*
     Equiv.Perm (Fin n) where
 toFun g := (pCyc hk0 hkn) ^ (Multiplicative.toAdd g.1).val * embC (prefS n k) g.2
 map_one' := by
   have : NeZero k := ⟨𝔓 hk0⟩
   simp
 map_mul' := fun g₁ g₂ => by
   have : NeZero k := ⟨𝔓 hk0⟩
   simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,map_mul]
   have hval : (Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val = ((Multiplicative.toAdd g₁.1).val + (Multiplicative.toAdd g₂.1).val) % k := by
     rw [<- Ĩ,𝔉,𝓾,𝓾]
   rw [hval,prefixCycle_pow_mod hk0 hkn,pow_add]
   have hcomm := prefixCycle_comm_embedCompl hk0 hkn (Multiplicative.toAdd g₂.1).val g₁.2
   calc
     (pCyc hk0 hkn) ^ (Multiplicative.toAdd g₁.1).val * (pCyc hk0 hkn) ^ (Multiplicative.toAdd g₂.1).val * (embC (prefS n k) g₁.2 * embC (prefS n k) g₂.2)
         = (pCyc hk0 hkn) ^ (Multiplicative.toAdd g₁.1).val * ((pCyc hk0 hkn) ^ (Multiplicative.toAdd g₂.1).val * embC (prefS n k) g₁.2) * embC (prefS n k) g₂.2 := by group
     _ = (pCyc hk0 hkn) ^ (Multiplicative.toAdd g₁.1).val * (embC (prefS n k) g₁.2 * (pCyc hk0 hkn) ^ (Multiplicative.toAdd g₂.1).val) * embC (prefS n k) g₂.2 := by rw [hcomm]
     _ = (pCyc hk0 hkn) ^ (Multiplicative.toAdd g₁.1).val * embC (prefS n k) g₁.2 * ((pCyc hk0 hkn) ^ (Multiplicative.toAdd g₂.1).val * embC (prefS n k) g₂.2) := by group
lemma act_mem_pref {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n)
   (g : Multiplicative (ZMod k) × Equiv.Perm {x : Fin n // x ∉ prefS n k}) (x : Fin n) :
   actionHom hk0 hkn g x ∈ prefS n k ↔ x ∈ prefS n k := by
 simp only [actionHom,MonoidHom.coe_mk,OneHom.coe_mk,Equiv.Perm.mul_apply]
 by_cases hx : x ∈ prefS n k
 . have hxlt : x.val < k := by simpa [prefS] using hx
   rw [emb_mem g.2 hx]
   have hlt : (((pCyc hk0 hkn) ^ (Multiplicative.toAdd g.1).val) x).val < k := by rw [pc_pow_lt hk0 hkn _ hxlt]; exact 𝒴          _ hk0
   simp [prefS,hxlt,hlt]
 . rw [emb_nmem g.2 hx]
   have hσnot : (g.2 ⟨x, hx⟩).1 ∉ prefS n k := (g.2 ⟨x, hx⟩).2
   have hσge : ¬ (g.2 ⟨x, hx⟩).1.val < k := by simpa [prefS] using hσnot
   rw [pc_pow_ge hk0 hkn _ hσge]
   exact ⟨fun h => False.elim (hσnot h), fun h => False.elim (hx h)⟩
lemma act_pow_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n)
   (g : Multiplicative (ZMod k) × Equiv.Perm {x : Fin n // x ∉ prefS n k}) (r : ℕ)
   {y : Fin n} (hy : y.val < k) :
   (((actionHom hk0 hkn g) ^ r) y).val = (y.val + r * (Multiplicative.toAdd g.1).val) % k := by
 induction r with
 | zero => simp [𝒰 hy]
 | succ r ih =>
   rw [pow_succ',Equiv.Perm.mul_apply]
   have hlt : (((actionHom hk0 hkn g) ^ r) y).val < k := by rw [ih]; exact 𝒴 _ hk0
   have hyT : ((actionHom hk0 hkn g) ^ r) y ∈ prefS n k := by
     simp only [prefS,𝒝,𝒣,true_and]
     exact hlt
   change (((pCyc hk0 hkn) ^ (Multiplicative.toAdd g.1).val)
     (embC (prefS n k) g.2 (((actionHom hk0 hkn g) ^ r) y))).val = _
   rw [emb_mem g.2 hyT,pc_pow_lt hk0 hkn _ hlt,ih,𝓛]
   have harith : y.val + r * (Multiplicative.toAdd g.1).val + (Multiplicative.toAdd g.1).val = y.val + (r + 1) * (Multiplicative.toAdd g.1).val := by ring
   rw [harith]
lemma dvd_hits_card {n k : ℕ} (hk0 : 0 < k) (hkn : k <= n) (μ : 𝒢             n) :
   (k / Nat.gcd k n) * (n - k).factorial ∣
     ((conjClass μ).filter fun π => HitsC π (prefS n k)).card := by
 have : NeZero k := ⟨𝔓 hk0⟩
 let G := Multiplicative (ZMod k) × Equiv.Perm {x : Fin n // x ∉ prefS n k}
 let φ : G →* Equiv.Perm (Fin n) := actionHom hk0 hkn
 let S := {π : Equiv.Perm (Fin n) // π ∈ conjClass μ /\ HitsC π (prefS n k)}
 let : MulAction G S :=
   { smul := fun g π =>
       ⟨φ g * π.1 * (φ g)⁻¹, ⟨mem_conjClass_conj.mpr π.2.1, (hits_conj (act_mem_pref hk0 hkn g)).mpr π.2.2⟩⟩
     one_smul := fun π => Subtype.ext (by
       change φ 1 * π.1 * (φ 1)⁻¹ = π.1
       simp [map_one])
     mul_smul := fun g₁ g₂ π => Subtype.ext (by
       change φ (g₁ * g₂) * π.1 * (φ (g₁ * g₂))⁻¹ = φ g₁ * (φ g₂ * π.1 * (φ g₂)⁻¹) * (φ g₁)⁻¹
       rw [map_mul]
       group) }
 have hcardS : 𝒪 S = ((conjClass μ).filter fun π => HitsC π (prefS n k)).card := by
   rw [Ĉ]
   congr 1
   ext π
   simp
 rw [<- hcardS]
 have hcardG : 𝒪 G = k * (n - k).factorial := by
   rw [𝔣]
   have h1 : 𝒪 (Multiplicative (ZMod k)) = k := by rw [𝒼 Multiplicative.toAdd,ħ]
   have h2 : 𝒪            (Equiv.Perm {x : Fin n // x ∉ prefS n k}) = (n - k).factorial := by
     rw [𝓧]
     congr 1
     rw [𝔧,𝒷,𝓭,card_prefixFinset hkn]
   rw [h1,h2]
 apply dvd_card_st (G := G)
 intro π
 let H : Subgroup G := MulAction.stabilizer G π
 let c : ℕ := 𝒪 H
 have hc_pos : 0 < c := Ĝ
 have hfst_inj : 𝕄 (fun h : H => h.1.1) := by
   intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
   have hinv : g₁⁻¹ * g₂ ∈ H := H.mul_mem (H.inv_mem hg₁) hg₂
   have hfst1 : (g₁⁻¹ * g₂).1 = 1 := by
     change g₁.1⁻¹ * g₂.1 = 1
     change g₁.1 = g₂.1 at heq
     rw [heq,inv_mul_cancel]
   have hcomm : φ (g₁⁻¹ * g₂) * π.1 = π.1 * φ (g₁⁻¹ * g₂) := by
     have hact : (g₁⁻¹ * g₂) • π = π := hinv
     have h1 : φ (g₁⁻¹ * g₂) * π.1 * (φ (g₁⁻¹ * g₂))⁻¹ = π.1 := congrArg Subtype.val hact
     exact eq_mul_of_mul_inv_eq h1
   have hfix_all : ∀ x : Fin n, embC (prefS n k) (g₁⁻¹ * g₂).2 x = x := by
     intro x
     have hφ_eq : φ (g₁⁻¹ * g₂) = embC (prefS n k) (g₁⁻¹ * g₂).2 := by simp [φ,actionHom,hfst1]
     rw [<- hφ_eq]
     obtain ⟨t, ht⟩ := π.2.2 x
     have hcomm_t : φ (g₁⁻¹ * g₂) * π.1 ^ t = π.1 ^ t * φ (g₁⁻¹ * g₂) := Commute.pow_right hcomm t
     have h1 : (π.1 ^ t) (φ (g₁⁻¹ * g₂) x) = (φ (g₁⁻¹ * g₂)) ((π.1 ^ t) x) := by
       have := congrArg (fun p : Equiv.Perm (Fin n) => p x) hcomm_t.symm
       simpa [Equiv.Perm.mul_apply] using this
     rw [hφ_eq,emb_mem _ ht] at h1
     rw [<- hφ_eq] at h1
     exact (π.1 ^ t).injective h1
   have hsnd1 : (g₁⁻¹ * g₂).2 = 1 := by
     ext ⟨x, hx⟩
     have h1 := hfix_all x
     rw [emb_nmem _ hx] at h1
     exact congrArg Fin.val h1
   have hg12 : g₁⁻¹ * g₂ = 1 := Prod.ext hfst1 hsnd1
   exact Subtype.ext (inv_mul_eq_one.mp hg12)
 let K : Subgroup (Multiplicative (ZMod k)) := H.map (MonoidHom.fst _ _)
 have hcardK : 𝒪 K = c := by
   symm
   refine 𝒼 ?_
   exact Equiv.ofBijective (fun h : H => ⟨h.1.1, ⟨h.1, h.2, rfl⟩⟩)
     ⟨fun h₁ h₂ heq => hfst_inj (congrArg Subtype.val heq),
      fun ⟨a, g, hg, hga⟩ => ⟨⟨g, hg⟩, Subtype.ext hga⟩⟩
 have hc_dvd_k : c ∣ k := by
   have h1 := Subgroup.card_subgroup_dvd_card K
   rw [𝔕,𝔕,hcardK, 𝒼 Multiplicative.toAdd,ħ] at h1
   exact h1
 have hc_dvd_n : c ∣ n := by
   by_cases hc1 : c = 1
   . rw [hc1]; exact one_dvd n
   . have hc2 : 2 <= c := by omega
     let d := k / c
     have hcd : c * d = k := 𝕇                   hc_dvd_k
     have hd_pos : 0 < d := by
       by_contra h0
       have : d = 0 := Nat.eq_zero_of_not_pos h0
       rw [this,mul_zero] at hcd
       omega
     have hd_lt_k : d < k := by nlinarith
     have hK_dvd : ∀ x : ZMod k, Multiplicative.ofAdd x ∈ K -> d ∣ x.val := by
       intro x hxK
       have hpow : (⟨Multiplicative.ofAdd x, hxK⟩ : K) ^ c = 1 := by rw [<- hcardK]; exact pow_card_eq_one
       have hpow' : (Multiplicative.ofAdd x) ^ c = 1 := congrArg Subtype.val hpow
       have hadd : c • x = 0 := by
         have := congrArg Multiplicative.toAdd hpow'
         simpa [toAdd_pow] using this
       have hcast : ((c * x.val : ℕ) : ZMod k) = 0 := by
         rw [Ł,𝓾,<- nsmul_eq_mul]
         exact hadd
       have hkdvd : k ∣ c * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
       have hkdvd' : c * d ∣ c * x.val := by simpa only [hcd] using hkdvd
       exact (ą hc_pos).mp hkdvd'
     let K_set : Finset (ZMod k) := 𝒧.filter           fun x : ZMod k => Multiplicative.ofAdd x ∈ K
     let D_set : Finset (ZMod k) := (𝒧 : Finset (Fin c)).image fun j : Fin c => ((j.val * d : ℕ) : ZMod k)
     have hK_sub_D : K_set ⊆ D_set := by
       intro x hx
       have hxK : Multiplicative.ofAdd x ∈ K := (𝒝.mp hx).2
       obtain ⟨q, hq⟩ := hK_dvd x hxK
       have hqlt : q < c := by
         have hxlt : x.val < k := x.val_lt
         rw [hq,<- hcd] at hxlt
         nlinarith
       refine 𝒩.mpr ⟨⟨q, hqlt⟩, 𝒣 _, ?_⟩
       have hmul : q * d = x.val := by linarith
       rw [hmul,𝓾]
     have hcardD : D_set.card = c := by
       rw [𝒽]
       . simp
       . intro j₁ j₂ heq
         have h1 : j₁.val * d < k := by rw [<- hcd]; exact 𝖖 j₁.isLt hd_pos
         have h2 : j₂.val * d < k := by rw [<- hcd]; exact 𝖖                           j₂.isLt hd_pos
         have hv := congrArg ZMod.val heq
         rw [𝕟 h1,𝕟 h2] at hv
         exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos hv)
     have hcardK_set : K_set.card = c := by
       rw [<- hcardK]
       have heq : 𝒪 K = K_set.card := by
         rw [Ĉ]
         refine 𝓷 (fun a _ => Multiplicative.toAdd a) ?_ ?_ ?_
         . intro a ha
           simp only [K_set,𝒝,𝒣,true_and]
           exact (𝒝.mp ha).2
         . intro a₁ _ a₂ _ h
           exact Multiplicative.toAdd.injective h
         . intro x hx
           exact ⟨Multiplicative.ofAdd x, 𝒝.mpr ⟨𝒣 _, (𝒝.mp hx).2⟩, rfl⟩
       exact heq.symm
     have hKD : K_set = D_set := 𝓰 hK_sub_D (by rw [hcardD,hcardK_set])
     have hd_mem_K : Multiplicative.ofAdd (d : ZMod k) ∈ K := by
       have hdD : (d : ZMod k) ∈ D_set := by
         refine 𝒩.mpr ⟨⟨1, by omega⟩, 𝒣 _, ?_⟩
         simp
       rw [<- hKD] at hdD
       exact (𝒝.mp hdD).2
     rcases hd_mem_K with ⟨g₀, hg₀H, hg₀fst⟩
     let h := φ g₀
     have hcomm : h * π.1 = π.1 * h := by
       have hact : g₀ • π = π := hg₀H
       exact eq_mul_of_mul_inv_eq (congrArg Subtype.val hact)
     have hg₀_val : (Multiplicative.toAdd g₀.1).val = d := by
       have h1 : Multiplicative.toAdd g₀.1 = (d : ZMod k) := by
         change g₀.1 = Multiplicative.ofAdd (d : ZMod k) at hg₀fst
         rw [hg₀fst]; rfl
       rw [h1,𝕟 hd_lt_k]
     have hfix_iff : ∀ (x : Fin n) (r : ℕ), (h ^ r) x = x ↔ c ∣ r := by
       intro x r
       obtain ⟨t, ht⟩ := π.2.2 x
       let y := (π.1 ^ t) x
       have hylt : y.val < k := by simpa [prefS] using ht
       have hcomm_rt : h ^ r * π.1 ^ t = π.1 ^ t * h ^ r := Commute.pow_pow hcomm r t
       have hxy : (h ^ r) x = x ↔ (h ^ r) y = y := by
         constructor
         . intro hx
           have h1 := congrArg (fun p : Equiv.Perm (Fin n) => p x) hcomm_rt
           simp only [Equiv.Perm.mul_apply] at h1
           change (h ^ r) y = (π.1 ^ t) ((h ^ r) x) at h1
           rw [h1,hx]
         . intro hy'
           have h1 := congrArg (fun p : Equiv.Perm (Fin n) => p x) hcomm_rt
           simp only [Equiv.Perm.mul_apply] at h1
           change (h ^ r) y = (π.1 ^ t) ((h ^ r) x) at h1
           rw [hy'] at h1
           exact (π.1 ^ t).injective h1.symm
       rw [hxy]
       have hval := act_pow_lt hk0 hkn g₀ r hylt
       rw [hg₀_val] at hval
       constructor
       . intro hy'
         have hmod : (y.val + r * d) % k = y.val := by rw [<- hval,hy']
         have hdiv := 𝕩 (y.val + r * d) k
         rw [hmod] at hdiv
         have hkdvd : k ∣ r * d := ⟨(y.val + r * d) / k, by omega⟩
         rw [<- hcd] at hkdvd
         have h1 : d * c ∣ d * r := by simpa [mul_comm] using hkdvd
         exact (ą hd_pos).mp h1
       . rintro ⟨q, rfl⟩
         ext
         rw [hval]
         have hmul : c * q * d = k * q := by rw [<- hcd]; ring
         rw [hmul,Nat.add_mul_mod_self_left,𝒰 hylt]
     have h_pow_c : h ^ c = 1 := by
       ext x
       simp [(hfix_iff x c).mpr (dvd_refl c)]
     have : NeZero c := ⟨𝔓 hc_pos⟩
     have h_pow_mod : ∀ r : ℕ, h ^ (r % c) = h ^ r := by
       intro r
       conv_rhs => rw [<- 𝕩 r c]
       rw [pow_add,pow_mul,h_pow_c,one_pow,one_mul]
     let : MulAction (Multiplicative (ZMod c)) (Fin n) :=
       { smul := fun a x => (h ^ (Multiplicative.toAdd a).val) x
         one_smul := fun x => by
           change (h ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod c))).val) x = x
           simp
         mul_smul := fun a b x => by
           change (h ^ (Multiplicative.toAdd (a * b)).val) x = (h ^ (Multiplicative.toAdd a).val) ((h ^ (Multiplicative.toAdd b).val) x)
           simp only [toAdd_mul]
           have hval : (Multiplicative.toAdd a + Multiplicative.toAdd b).val = ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % c := by
             rw [<- Ĩ,𝔉,𝓾,𝓾]
           rw [hval,h_pow_mod,pow_add,Equiv.Perm.mul_apply] }
     have hndvd : c ∣ 𝒪 (Fin n) := by
       apply dvd_card_st (G := Multiplicative (ZMod c))
       intro x
       have hstab1 : 𝒪 (MulAction.stabilizer (Multiplicative (ZMod c)) x) = 1 := by
         have heq : 𝒪 (MulAction.stabilizer (Multiplicative (ZMod c)) x) = 𝒪 ({1} : Set (Multiplicative (ZMod c))) := by
           refine 𝒼 ?_
           exact
             { toFun := fun ⟨a, ha⟩ => ⟨a, by
                 have hdiv : c ∣ (Multiplicative.toAdd a).val := (hfix_iff x _).mp ha
                 have hlt : (Multiplicative.toAdd a).val < c := (Multiplicative.toAdd a).val_lt
                 have hv0 : (Multiplicative.toAdd a).val = 0 := by
                   rcases hdiv with ⟨q, hq⟩
                   cases q with
                   | zero => simpa using hq
                   | succ q => nlinarith
                 have ha0 : Multiplicative.toAdd a = 0 := by rw [<- 𝓾 (Multiplicative.toAdd a),hv0]; simp
                 have ha1 : a = 1 := Multiplicative.toAdd.injective (by simpa using ha0)
                 simp [ha1]⟩
               invFun := fun ⟨a, ha⟩ => ⟨a, by
                 have ha1 : a = 1 := by simpa using ha
                 subst ha1; exact one_smul _ x⟩
               left_inv := fun ⟨_, _⟩ => rfl
               right_inv := fun ⟨_, _⟩ => rfl }
         rw [heq]; simp
       rw [𝔕,hstab1,mul_one,𝒼 Multiplicative.toAdd,ħ]
     simpa using hndvd
 have hc_dvd_gcd : c ∣ Nat.gcd k n := Ę hc_dvd_k hc_dvd_n
 obtain ⟨q, hq⟩ := hc_dvd_gcd
 rw [hcardG,𝔕]
 refine ⟨q, ?_⟩
 have hgcd_mul : (k / Nat.gcd k n) * Nat.gcd k n = k := 𝔟 (𝔗 k n)
 calc
   k * (n - k).factorial
       = ((k / Nat.gcd k n) * Nat.gcd k n) * (n - k).factorial := by rw [hgcd_mul]
   _ = ((k / Nat.gcd k n) * (c * q)) * (n - k).factorial := by rw [hq]
   _ = (k / Nat.gcd k n) * (n - k).factorial * c * q := by ring
theorem gScale_dvd_Q_u_coeff {n : ℕ} (hn : 2 <= n) (μ : 𝒢             n) (s : ℕ) (hs : s < n) :
   (gScale n s : ℤ) ∣ (Q_u μ).coeff s := by
 rw [<- Int.natAbs_dvd_natAbs,ģ]
 rw [Qu_abs_ch (by omega) μ s hs]
 have hk0 : 0 < s + 1 := 𝕿 s
 have hkn : s + 1 <= n := 𝔺 hs
 obtain ⟨q, hq⟩ := dvd_hits_card hk0 hkn μ
 refine ⟨q, ?_⟩
 have hden_pos : 0 < s.factorial * Nat.gcd (s + 1) n := 𝕗 (𝓆 s) (Nat.gcd_pos_of_pos_left n hk0)
 apply Ě hden_pos
 have hch : 𝒜 n (s + 1) * (s + 1).factorial * (n - (s + 1)).factorial = n.factorial := 𝓯 hkn
 have hgcd : ((s + 1) / Nat.gcd (s + 1) n) * Nat.gcd (s + 1) n = s + 1 := 𝔟 (𝔗 (s + 1) n)
 calc
   𝒜 n (s + 1) * ((conjClass μ).filter fun π => HitsC π (prefS n (s + 1))).card * (s.factorial * Nat.gcd (s + 1) n)
       = 𝒜 n (s + 1) * ((s + 1) / Nat.gcd (s + 1) n * (n - (s + 1)).factorial * q) * (s.factorial * Nat.gcd (s + 1) n) := by rw [hq]
   _ = (𝒜 n (s + 1) * (((s + 1) / Nat.gcd (s + 1) n) * Nat.gcd (s + 1) n * s.factorial) * (n - (s + 1)).factorial) * q := by ring
   _ = (𝒜 n (s + 1) * ((s + 1) * s.factorial) * (n - (s + 1)).factorial) * q := by rw [hgcd]
   _ = (𝒜 n (s + 1) * (s + 1).factorial * (n - (s + 1)).factorial) * q := by rw [𝓢]
   _ = n.factorial * q := by rw [hch]
   _ = gScale n s * (s.factorial * Nat.gcd (s + 1) n) * q := by rw [gScale_mul_eq_factorial hs]
   _ = gScale n s * q * (s.factorial * Nat.gcd (s + 1) n) := by ring
end HitsAndAction
lemma coeff_one_sub_one_sub_X_pow_zero (a : ℕ) :
   ((1 : Polynomial ℤ) - (1 - X) ^ a).coeff 0 = 0 := by
 rw [coeff_zero_eq_eval_zero]
 simp
lemma coeff_one_sub_one_sub_X_pow_one (a : ℕ) :
   ((1 : Polynomial ℤ) - (1 - X) ^ a).coeff 1 = (a : ℤ) := by
 induction a with
 | zero => simp
 | succ a ih =>
   have hstep : (1 : Polynomial ℤ) - (1 - X) ^ (a + 1) = ((1 : Polynomial ℤ) - (1 - X) ^ a) + (1 - X) ^ a * X := by
     rw [pow_succ]; ring
   rw [hstep,coeff_add,ih,coeff_mul_X,coeff_zero_eq_eval_zero]
   simp
lemma prod_osu_lt (s : Multiset ℕ) :
   (∀ j < s.card, ((s.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff j = 0) ∧
   ((s.map fun a => (1 : Polynomial ℤ) - (1 - X) ^ a).prod).coeff s.card = (s.prod : ℤ) := by
 induction s using 𝓺 with
 | empty => refine ⟨fun j hj => by simp at hj, by simp⟩
 | cons a s ih =>
   rcases ih with ⟨ih_lt, ih_eq⟩
   simp only [𝓔,𝓌,Ċ,Ł]
   constructor
   . intro j hj
     rw [coeff_mul]
     apply 𝒬
     intro x hx
     have hsum : x.1 + x.2 = j := by simpa using hx
     by_cases hx1 : x.1 = 0
     . rw [hx1,coeff_one_sub_one_sub_X_pow_zero,zero_mul]
     . have hx2 : x.2 < s.card := by omega
       rw [ih_lt x.2 hx2,mul_zero]
   . rw [coeff_mul]
     rw [𝒦 (1,s.card)]
     . rw [coeff_one_sub_one_sub_X_pow_one,ih_eq]
     . intro x hx hne
       have hsum : x.1 + x.2 = s.card + 1 := by simpa using hx
       by_cases hx1 : x.1 = 0
       . rw [hx1,coeff_one_sub_one_sub_X_pow_zero,zero_mul]
       . have hx1_ge : 2 <= x.1 := by
           by_contra hlt
           have hx1_eq : x.1 = 1 := by omega
           have hx2_eq : x.2 = s.card := by omega
           exact hne (Prod.ext hx1_eq hx2_eq)
         have hx2 : x.2 < s.card := by omega
         rw [ih_lt x.2 hx2,mul_zero]
     . intro hnot
       exact False.elim (hnot (by simp [add_comm]))
lemma Q_u_coeff_lt_parts_card {n : ℕ} (hn : 1 <= n) (μ : 𝒢 n)
   {j : ℕ} (hj : j + 1 < μ.parts.card) :
   (Q_u μ).coeff j = 0 := by
 have h1 : (Q_u μ).coeff j = (X * Q_u μ).coeff (j + 1) := by rw [mul_comm,coeff_mul_X]
 rw [h1,X_mul_Q_u hn μ,coeff_smul,smul_eq_mul, (prod_osu_lt μ.parts).1 (j + 1) hj,mul_zero]
lemma Q_u_coeff_parts_card_sub_one {n : ℕ} (hn : 1 <= n) (μ : 𝒢             n) :
   (Q_u μ).coeff (μ.parts.card - 1) = (((conjClass μ).card * μ.parts.prod : ℕ) : ℤ) := by
 have hne : μ.parts ≠ 0 := by
   intro h0
   have hs := μ.parts_sum
   rw [h0,𝔡] at hs
   omega
 have hpos : 1 <= μ.parts.card := by
   obtain ⟨a, ha⟩ := 𝓬 hne
   exact 𝔺 (Đ.mpr hne)
 have h1 : (Q_u μ).coeff (μ.parts.card - 1) = (X * Q_u μ).coeff (μ.parts.card - 1 + 1) := by rw [mul_comm,coeff_mul_X]
 rw [h1,𝓮 hpos,X_mul_Q_u hn μ,coeff_smul,smul_eq_mul, (prod_osu_lt μ.parts).2]
 push_cast
 rfl
lemma card_conjClass_mul_card_centralizer {n : ℕ} {μ : 𝒢 n}
   {σ₀ : Equiv.Perm (Fin n)} (hσ₀ : σ₀ ∈ conjClass μ) :
   (conjClass μ).card * 𝒪 {g : Equiv.Perm (Fin n) // g * σ₀ = σ₀ * g} = n.factorial := by
 classical
 let G := Equiv.Perm (Fin n)
 let f : G -> {τ : G // τ ∈ conjClass μ} :=
   fun g => ⟨g * σ₀ * g⁻¹, mem_conjClass_conj.mpr hσ₀⟩
 have hfib := 𝒼 (Equiv.sigmaFiberEquiv f)
 rw [𝕆] at hfib
 have hconst : ∀ τ : {τ : G // τ ∈ conjClass μ}, 𝒪 {g : G // f g = τ} = 𝒪 {h : G // h * σ₀ = σ₀ * h} := by
   intro τ
   have hct : σ₀.cycleType = τ.1.cycleType := by rw [mem_conjClass_iff_cycleType.mp hσ₀,mem_conjClass_iff_cycleType.mp τ.2]
   have hconj : IsConj σ₀ τ.1 := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct
   obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hconj
   refine 𝒼 ?_
   exact
     { toFun := fun ⟨g, hg⟩ => ⟨g₀⁻¹ * g, by
         have hg' : g * σ₀ * g⁻¹ = τ.1 := congrArg Subtype.val hg
         have heq : g * σ₀ * g⁻¹ = g₀ * σ₀ * g₀⁻¹ := hg'.trans hg₀.symm
         have h1 : g₀⁻¹ * (g * σ₀ * g⁻¹) * g = g₀⁻¹ * (g₀ * σ₀ * g₀⁻¹) * g := by rw [heq]
         simpa [mul_assoc] using h1⟩
       invFun := fun ⟨h, hh⟩ => ⟨g₀ * h, Subtype.ext (by
         calc
           (g₀ * h) * σ₀ * (g₀ * h)⁻¹ = g₀ * (h * σ₀) * (h⁻¹ * g₀⁻¹) := by rw [mul_inv_rev]; simp only [mul_assoc]
           _ = g₀ * (σ₀ * h) * (h⁻¹ * g₀⁻¹) := by rw [hh]
           _ = g₀ * σ₀ * g₀⁻¹ := by simp [mul_assoc]
           _ = τ.1 := hg₀)⟩
       left_inv := fun ⟨g, _⟩ => Subtype.ext (by group)
       right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
 simp_rw [hconst,𝓃,𝓙,smul_eq_mul,𝓭] at hfib
 rw [hfib,𝓧,𝒷]
def hookPart (n s : ℕ) (hs : s < n) : 𝒢 n where
 parts := (n - s) ::ₘ 𝓉 s 1
 parts_pos := by
   intro a ha
   rcases 𝔢.mp ha with rfl | h
   . omega
   . rw [𝔄 h]; omega
 parts_sum := by simp [𝓮 (le_of_lt hs)]
lemma hookPart_parts_card {n s : ℕ} (hs : s < n) :
   (hookPart n s hs).parts.card = s + 1 := by
 simp [hookPart]
lemma hookPart_parts_prod {n s : ℕ} (hs : s < n) :
   (hookPart n s hs).parts.prod = n - s := by
 simp [hookPart]
lemma hookPart_coeff_last {n : ℕ} (hn : 1 <= n) :
   (Q_u (hookPart n (n - 1) (by omega))).coeff (n - 1) = 1 := by
 have hcard : (hookPart n (n - 1) (by omega)).parts.card - 1 = n - 1 := by rw [hookPart_parts_card]; omega
 have hQ := Q_u_coeff_parts_card_sub_one hn (hookPart n (n - 1) (by omega))
 rw [hcard,hookPart_parts_prod] at hQ
 rw [hQ]
 have h1 : n - (n - 1) = 1 := by omega
 rw [h1,mul_one]
 have hcc : conjClass (hookPart n (n - 1) (by omega)) = {1} := by
   ext σ
   rw [mem_conjClass_iff_cycleType,𝒳]
   have hfilt : (hookPart n (n - 1) (by omega)).parts.filter (2 <= ·) = 0 := by
     simp only [hookPart,𝕡]
     have h1' : ¬ 2 <= n - (n - 1) := by omega
     simp [h1',multiset_filter_replicate_one_two_le]
   rw [hfilt,Equiv.Perm.cycleType_eq_zero]
 rw [hcc,𝓼]
 simp
lemma hp_coeff_lt {n s : ℕ} (hs : s + 1 < n) :
   (Q_u (hookPart n s (by omega))).coeff s = ((n.factorial / s.factorial : ℕ) : ℤ) := by
 have hn : 1 <= n := by omega
 have hcard : (hookPart n s (by omega)).parts.card - 1 = s := by rw [hookPart_parts_card]; omega
 have hQ := Q_u_coeff_parts_card_sub_one hn (hookPart n s (by omega))
 rw [hcard,hookPart_parts_prod] at hQ
 rw [hQ]
 let L := n - s
 have hL2 : 2 <= L := by omega
 have hL0 : 0 < L := by omega
 have hLn : L <= n := by omega
 let σ₀ : Equiv.Perm (Fin n) := pCyc hL0 hLn
 have hsupp : σ₀.support = prefS n L := by
   ext i
   simp only [Equiv.Perm.mem_support,prefS,𝒝,𝒣,true_and]
   by_cases hi : i.val < L
   . simp only [hi,iff_true]
     intro heq
     have hv := congrArg Fin.val heq
     rw [pc_lt hL0 hLn hi] at hv
     by_cases hi1 : i.val + 1 < L
     . rw [𝒰 hi1] at hv; omega
     . have hiL : i.val + 1 = L := by omega
       rw [hiL,𝔰] at hv; omega
   . simp [σ₀,hi,pc_ge hL0 hLn hi]
 have hcyc : σ₀.IsCycle := by
   refine ⟨⟨0, by omega⟩, ?_, ?_⟩
   . exact Equiv.Perm.mem_support.mp (by rw [hsupp]; simp [prefS,hL0])
   . intro y hy
     have hylt : y.val < L := by
       have hmem : y ∈ prefS n L := hsupp ▸ Equiv.Perm.mem_support.mpr hy
       simpa [prefS] using hmem
     refine ⟨(y.val : ℤ), ?_⟩
     rw [zpow_natCast]
     ext
     rw [pc_pow_lt hL0 hLn y.val (by omega)]
     simp [𝒰 hylt]
 have hσ₀_mem : σ₀ ∈ conjClass (hookPart n s (by omega)) := by
   rw [mem_conjClass_iff_cycleType,hcyc.cycleType,hsupp,card_prefixFinset hLn]
   have hfilt : (hookPart n s (by omega)).parts.filter (2 <= ·) = {L} := by
     simp only [hookPart,𝕡]
     have hLge : 2 <= n - s := hL2
     simp only [hLge,↓reduceIte]
     rw [multiset_filter_replicate_one_two_le]
     rfl
   exact hfilt.symm
 have hcent : 𝒪 {g : Equiv.Perm (Fin n) // g * σ₀ = σ₀ * g} = L * s.factorial := by
   have heq : 𝒪 {g : Equiv.Perm (Fin n) // g * σ₀ = σ₀ * g} = 𝒪 (Fin L × Equiv.Perm {x : Fin n // L <= x.val}) := by
     refine 𝒼 ?_
     refine
       { toFun := fun ⟨g, hg⟩ =>
           (⟨(g ⟨0, by omega⟩).val, by
               have h0 : σ₀ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := Equiv.Perm.mem_support.mp (by rw [hsupp]; simp [prefS,hL0])
               have hg0 : σ₀ (g ⟨0, by omega⟩) ≠ g ⟨0, by omega⟩ := by
                 intro heq
                 have h1 : g (σ₀ ⟨0, by omega⟩) = g ⟨0, by omega⟩ := by
                   have hmul := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) hg
                   simp only [Equiv.Perm.mul_apply] at hmul
                   exact hmul.trans heq
                 exact h0 (g.injective h1)
               have hmem : g ⟨0, by omega⟩ ∈ prefS n L := hsupp ▸ Equiv.Perm.mem_support.mpr hg0
               simpa [prefS] using hmem⟩,
            { toFun := fun ⟨x, hx⟩ => ⟨g x, by
                 by_contra hlt
                 push Not at hlt
                 have hgx : σ₀ (g x) ≠ g x := Equiv.Perm.mem_support.mp (by rw [hsupp]; simp [prefS,hlt])
                 have hxfix : σ₀ x = x := pc_ge hL0 hLn (by omega)
                 have hmul := congrArg (fun p : Equiv.Perm (Fin n) => p x) hg
                 simp only [Equiv.Perm.mul_apply] at hmul
                 rw [hxfix] at hmul
                 exact hgx hmul.symm⟩
              invFun := fun ⟨x, hx⟩ => ⟨g.symm x, by
                 by_contra hlt
                 push Not at hlt
                 have hgx : σ₀ (g.symm x) ≠ g.symm x := Equiv.Perm.mem_support.mp (by rw [hsupp]; simp [prefS,hlt])
                 have hxfix : σ₀ x = x := pc_ge hL0 hLn (by omega)
                 have hginv : g.symm * σ₀ = σ₀ * g.symm := by
                   have h1 : g⁻¹ * σ₀ = σ₀ * g⁻¹ := by
                     calc
                       g⁻¹ * σ₀ = g⁻¹ * (σ₀ * g) * g⁻¹ := by group
                       _ = g⁻¹ * (g * σ₀) * g⁻¹ := by rw [hg]
                       _ = σ₀ * g⁻¹ := by group
                   exact h1
                 have hmul := congrArg (fun p : Equiv.Perm (Fin n) => p x) hginv
                 simp only [Equiv.Perm.mul_apply] at hmul
                 rw [hxfix] at hmul
                 exact hgx hmul.symm⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (g.symm_apply_apply x)
              right_inv := fun ⟨x, _⟩ => Subtype.ext (g.apply_symm_apply x) })
         invFun := fun ⟨a, ρ⟩ =>
           ⟨{ toFun := fun i =>
                 if hi : i.val < L then
                   ⟨(i.val + a.val) % L, 𝕐 (𝒴 _ hL0) hLn⟩
                 else (ρ ⟨i, by omega⟩).1
              invFun := fun i =>
                 if hi : i.val < L then
                   ⟨(i.val + (L - a.val)) % L, 𝕐 (𝒴 _ hL0) hLn⟩
                 else (ρ.symm ⟨i, by omega⟩).1
              left_inv := fun i => by
                 by_cases hi : i.val < L
                 . have h1 : (i.val + a.val) % L < L := 𝒴 _ hL0
                   simp only [hi,↓reduceDIte,h1]
                   exact Fin.ext (mod_add_sub_cancel hi a.isLt)
                 . have hge : ¬ (ρ ⟨i, by omega⟩).1.val < L := not_lt.mpr (ρ ⟨i, by omega⟩).2
                   simp [hi,hge]
              right_inv := fun i => by
                 by_cases hi : i.val < L
                 . have h1 : (i.val + (L - a.val)) % L < L := 𝒴 _ hL0
                   simp only [hi,↓reduceDIte,h1]
                   exact Fin.ext (mod_sub_add_cancel hi a.isLt)
                 . have hge : ¬ (ρ.symm ⟨i, by omega⟩).1.val < L := not_lt.mpr (ρ.symm ⟨i, by omega⟩).2
                   simp [hi,hge] },
            by
              ext i
              simp only [Equiv.Perm.mul_apply,Equiv.coe_fn_mk]
              by_cases hi : i.val < L
              . have h1 : (σ₀ i).val < L := by
                  rw [pc_lt hL0 hLn hi]; exact 𝒴 _ hL0
                have h2 : (i.val + a.val) % L < L := 𝒴 _ hL0
                simp only [hi,h1,↓reduceDIte]
                rw [pc_lt hL0 hLn hi,pc_lt hL0 hLn h2, 𝓛,𝓛]
                congr 1; ring
              . have hge : ¬ (ρ ⟨i, by omega⟩).1.val < L := not_lt.mpr (ρ ⟨i, by omega⟩).2
                rw [pc_ge hL0 hLn hi,dif_neg hi, pc_ge hL0 hLn hge]⟩
         left_inv := fun ⟨g, hg⟩ => by
           apply Subtype.ext
           ext i
           simp only [Equiv.coe_fn_mk]
           by_cases hi : i.val < L
           . simp only [hi,↓reduceDIte]
             have hcomm_i : g * σ₀ ^ i.val = σ₀ ^ i.val * g := Commute.pow_right hg i.val
             have hgi : g ((σ₀ ^ i.val) ⟨0, by omega⟩) = (σ₀ ^ i.val) (g ⟨0, by omega⟩) := by
               have := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) hcomm_i
               simpa [Equiv.Perm.mul_apply] using this
             have hpow0 : (σ₀ ^ i.val) ⟨0, by omega⟩ = i := by
               ext
               rw [pc_pow_lt hL0 hLn i.val (by omega)]
               simp [𝒰 hi]
             rw [hpow0] at hgi
             have hg0_lt : (g ⟨0, by omega⟩).val < L := by
               have h0 : σ₀ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := Equiv.Perm.mem_support.mp (by rw [hsupp]; simp [prefS,hL0])
               have hg0 : σ₀ (g ⟨0, by omega⟩) ≠ g ⟨0, by omega⟩ := by
                 intro heq
                 have hmul := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨0, by omega⟩) hg
                 simp only [Equiv.Perm.mul_apply] at hmul
                 exact h0 (g.injective (hmul.trans heq))
               have hmem : g ⟨0, by omega⟩ ∈ prefS n L := hsupp ▸ Equiv.Perm.mem_support.mpr hg0
               simpa [prefS] using hmem
             rw [hgi,pc_pow_lt hL0 hLn i.val hg0_lt,add_comm]
           . simp [hi]
         right_inv := fun ⟨a, ρ⟩ => by
           apply Prod.ext
           . apply Fin.ext
             simp [hL0,𝒰 a.isLt]
           . ext ⟨x, hx⟩
             have hnot : ¬ x.val < L := not_lt.mpr hx
             simp [hnot] }
   rw [heq,𝔣,𝒷,𝓧]
   congr 2
   have hcard_ge : 𝒪 {x : Fin n // L <= x.val} = s := by
     have h1 : 𝒪 {x : Fin n // L <= x.val} = 𝒪 {x : Fin n // x ∉ prefS n L} := by
       refine 𝒼 ?_
       exact
         { toFun := fun ⟨x, hx⟩ => ⟨x, by simp [prefS]; omega⟩
           invFun := fun ⟨x, hx⟩ => ⟨x, by simp [prefS] at hx; omega⟩
           left_inv := fun ⟨_, _⟩ => rfl
           right_inv := fun ⟨_, _⟩ => rfl }
     rw [h1,𝔧,𝒷,𝓭,card_prefixFinset hLn]
     omega
   exact hcard_ge
 have horb := card_conjClass_mul_card_centralizer hσ₀_mem
 rw [hcent] at horb
 have hmul : (conjClass (hookPart n s (by omega))).card * L = n.factorial / s.factorial := by
   have h1 : ((conjClass (hookPart n s (by omega))).card * L) * s.factorial = n.factorial := by linarith
   rw [<- h1,𝔵 _ (𝓆 s)]
 exact_mod_cast hmul
def twosPart (p : ℕ) : 𝒢 (2 * p) where
 parts := 𝓉 p 2
 parts_pos := by
   intro a ha
   rw [𝔄 ha]
   omega
 parts_sum := by simp [mul_comm]
lemma twosPart_parts_card (p : ℕ) : (twosPart p).parts.card = p := by simp [twosPart]
lemma twosPart_parts_prod (p : ℕ) : (twosPart p).parts.prod = 2 ^ p := by simp [twosPart]
def pairEquiv (p : ℕ) : Fin (2 * p) ≃ Fin p × Bool where
 toFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
 invFun x := ⟨2 * x.1.val + if x.2 then 1 else 0, by cases x.2 <;> dsimp <;> omega⟩
 left_inv i := by
   apply Fin.ext
   by_cases h : i.val % 2 = 1
   . simp [h]; omega
   . simp [h]; omega
 right_inv x := by
   rcases x with ⟨j, b⟩
   cases b
   . apply Prod.ext
     . apply Fin.ext; dsimp; omega
     . dsimp; rw [decide_eq_false_iff_not]; omega
   . apply Prod.ext
     . apply Fin.ext; dsimp; omega
     . dsimp; rw [decide_eq_true_iff]; omega
def pairFlip (p : ℕ) : Equiv.Perm (Fin p × Bool) where
 toFun x := (x.1, !x.2)
 invFun x := (x.1, !x.2)
 left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
 right_inv := fun ⟨_, b⟩ => by cases b <;> rfl
lemma pairFlip_apply (p : ℕ) (x : Fin p × Bool) : pairFlip p x = (x.1, !x.2) := rfl
lemma twosPart_coeff {p : ℕ} (hp : 1 <= p) :
   (Q_u (twosPart p)).coeff (p - 1) = (((2 * p).factorial / p.factorial : ℕ) : ℤ) := by
 have hn : 1 <= 2 * p := by omega
 have hcard : (twosPart p).parts.card - 1 = p - 1 := by rw [twosPart_parts_card]
 have hQ := Q_u_coeff_parts_card_sub_one hn (twosPart p)
 rw [hcard,twosPart_parts_prod] at hQ
 rw [hQ]
 let e := pairEquiv p
 let flip := pairFlip p
 let σ₀ : Equiv.Perm (Fin (2 * p)) := e.trans (flip.trans e.symm)
 let c : Fin p -> Equiv.Perm (Fin (2 * p)) :=
   fun j => Equiv.swap (e.symm (j, false)) (e.symm (j, true))
 have hc_ne : ∀ j : Fin p, e.symm (j, false) ≠ e.symm (j, true) := by
   intro j heq
   have := e.symm.injective heq
   simp at this
 have hσ₀_apply_false : ∀ j : Fin p, σ₀ (e.symm (j, false)) = e.symm (j, true) := by intro j; simp [σ₀,flip,pairFlip_apply]
 have hσ₀_apply_true : ∀ j : Fin p, σ₀ (e.symm (j, true)) = e.symm (j, false) := by intro j; simp [σ₀,flip,pairFlip_apply]
 have hcf : σ₀.cycleFactorsFinset = (𝒧           : Finset (Fin p)).image c := by
   ext τ
   simp only [𝒩,𝒣,true_and]
   constructor
   . intro hτ
     have hpos : 0 < τ.support.card := lt_of_lt_of_le (by omega)
         (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1.two_le_card_support
     obtain ⟨x, hx⟩ := 𝕞.mp hpos
     let j := (e x).1
     refine ⟨j, ?_⟩
     have hcj_mem : c j ∈ σ₀.cycleFactorsFinset := by
       rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
       refine ⟨Equiv.Perm.isCycle_swap (hc_ne j), ?_⟩
       intro a ha
       rw [Equiv.Perm.support_swap (hc_ne j)] at ha
       rcases 𝓁.mp ha with rfl | ha
       . rw [hσ₀_apply_false,Equiv.swap_apply_left]
       . rw [𝒳.mp ha,hσ₀_apply_true,Equiv.swap_apply_right]
     have hx_in_cj : x ∈ (c j).support := by
       rw [Equiv.Perm.support_swap (hc_ne j)]
       have hex : x = e.symm (e x) := (e.symm_apply_apply x).symm
       rcases hb : (e x).2 with _ | _
       . have hx' : x = e.symm (j, false) := by
           rw [hex]; congr 1; exact Prod.ext rfl hb
         rw [hx']; exact 𝓂 _ _
       . have hx' : x = e.symm (j, true) := by
           rw [hex]; congr 1; exact Prod.ext rfl hb
         rw [hx']; exact 𝓜 (𝒭 _)
     by_contra hne
     have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ₀ hcj_mem hτ hne
     rcases hdisj x with h | h
     . exact (Equiv.Perm.mem_support.mp hx_in_cj) h
     . exact (Equiv.Perm.mem_support.mp hx) h
   . rintro ⟨j, rfl⟩
     rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
     refine ⟨Equiv.Perm.isCycle_swap (hc_ne j), ?_⟩
     intro a ha
     rw [Equiv.Perm.support_swap (hc_ne j)] at ha
     rcases 𝓁.mp ha with rfl | ha
     . rw [hσ₀_apply_false,Equiv.swap_apply_left]
     . rw [𝒳.mp ha,hσ₀_apply_true,Equiv.swap_apply_right]
 have hc_inj : 𝕄 c := by
   intro j₁ j₂ heq
   have h1 := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q (e.symm (j₁, false))) heq
   simp only [c,Equiv.swap_apply_left] at h1
   by_cases hne : j₁ = j₂
   . exact hne
   . have ha : e.symm (j₁, false) ≠ e.symm (j₂, false) := fun h =>
       hne (congrArg Prod.fst (e.symm.injective h))
     have hb : e.symm (j₁, false) ≠ e.symm (j₂, true) := fun h => hne (congrArg Prod.fst (e.symm.injective h))
     rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h1
     exact False.elim (hc_ne j₁ h1.symm)
 have hσ₀_mem : σ₀ ∈ conjClass (twosPart p) := by
   rw [mem_conjClass_iff_cycleType,Equiv.Perm.cycleType_def,hcf]
   rw [𝔎 (fun j₁ _ j₂ _ h => hc_inj h),𝓣]
   have hfun : ((𝕏 ∘ Equiv.Perm.support) ∘ c) = fun _ : Fin p => 2 := by
     funext j
     simp only [𝔔,c]
     exact Equiv.Perm.card_support_swap (hc_ne j)
   rw [hfun,ć]
   change 𝓉 (𝒧 : Finset (Fin p)).card 2 = _
   rw [𝓙,𝒷]
   have hfilt : (twosPart p).parts.filter (2 <= ·) = 𝓉 p 2 := by
     apply 𝔳.mpr
     intro a ha
     simp only [twosPart] at ha
     rw [𝔄 ha]
   exact hfilt.symm
 have hcent : 𝒪 {g : Equiv.Perm (Fin (2 * p)) // g * σ₀ = σ₀ * g} = p.factorial * 2 ^ p := by
   have heq1 : 𝒪 {g : Equiv.Perm (Fin (2 * p)) // g * σ₀ = σ₀ * g} = 𝒪 {g' : Equiv.Perm (Fin p × Bool) // g' * flip = flip * g'} := by
     refine 𝒼 ?_
     exact
       { toFun := fun ⟨g, hg⟩ => ⟨e.symm.trans (g.trans e), by
           apply Equiv.Perm.ext
           intro x
           have h1 := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => e (q (e.symm x))) hg
           simpa [σ₀,Equiv.Perm.mul_apply] using h1⟩
         invFun := fun ⟨g', hg'⟩ => ⟨e.trans (g'.trans e.symm), by
           apply Equiv.Perm.ext
           intro x
           have h1 := congrArg (fun q : Equiv.Perm (Fin p × Bool) => e.symm (q (e x))) hg'
           simpa [σ₀,Equiv.Perm.mul_apply] using h1⟩
         left_inv := fun ⟨g, _⟩ => Subtype.ext (Equiv.Perm.ext fun x => by simp)
         right_inv := fun ⟨g', _⟩ => Subtype.ext (Equiv.Perm.ext fun x => by simp) }
   have heq2 : 𝒪 {g' : Equiv.Perm (Fin p × Bool) // g' * flip = flip * g'} = 𝒪 (Equiv.Perm (Fin p) × (Fin p -> Bool)) := by
     refine 𝒼 ?_
     refine
       { toFun := fun ⟨g', hg'⟩ =>
           have hg_flip : ∀ j b, g' (j, !b) = ((g' (j, b)).1, !(g' (j, b)).2) := by
             intro j b
             have h1 := congrArg (fun q : Equiv.Perm (Fin p × Bool) => q (j, b)) hg'
             simpa [flip,pairFlip_apply,Equiv.Perm.mul_apply] using h1
           have hginv_flip : ∀ j b, g'.symm (j, !b) = ((g'.symm (j, b)).1, !(g'.symm (j, b)).2) := by
             intro j b
             have hginv : g'.symm * flip = flip * g'.symm := by
               have h1 : g'⁻¹ * flip = flip * g'⁻¹ := by
                 calc
                   g'⁻¹ * flip = g'⁻¹ * (flip * g') * g'⁻¹ := by group
                   _ = g'⁻¹ * (g' * flip) * g'⁻¹ := by rw [hg']
                   _ = flip * g'⁻¹ := by group
               exact h1
             have h1 := congrArg (fun q : Equiv.Perm (Fin p × Bool) => q (j, b)) hginv
             simpa [flip,pairFlip_apply,Equiv.Perm.mul_apply] using h1
           ({ toFun := fun j => (g' (j, false)).1
              invFun := fun j => (g'.symm (j, false)).1
              left_inv := fun j => by
                dsimp only
                rcases h : g' (j, false) with ⟨k, b⟩
                have hinv : g'.symm (k, b) = (j, false) := by rw [<- h]; exact g'.symm_apply_apply (j, false)
                dsimp only
                cases b
                . exact congrArg Prod.fst hinv
                . have h1 := hginv_flip k true
                  simp only [ķ] at h1
                  rw [h1,hinv]
              right_inv := fun j => by
                dsimp only
                rcases h : g'.symm (j, false) with ⟨k, b⟩
                have hfwd : g' (k, b) = (j, false) := by rw [<- h]; exact g'.apply_symm_apply (j, false)
                dsimp only
                cases b
                . exact congrArg Prod.fst hfwd
                . have h1 := hg_flip k true
                  simp only [ķ] at h1
                  rw [h1,hfwd] },
            fun j => (g' (j, false)).2)
         invFun := fun ⟨ρ, f⟩ =>
           ⟨{ toFun := fun x => (ρ x.1, xor (f x.1) x.2)
              invFun := fun x => (ρ.symm x.1, xor (f (ρ.symm x.1)) x.2)
              left_inv := fun ⟨j, b⟩ => by
                apply Prod.ext
                . exact ρ.symm_apply_apply j
                . dsimp only
                  rw [ρ.symm_apply_apply]
                  cases f j <;> cases b <;> rfl
              right_inv := fun ⟨j, b⟩ => by
                apply Prod.ext
                . exact ρ.apply_symm_apply j
                . dsimp only
                  cases f (ρ.symm j) <;> cases b <;> rfl },
            by
              ext ⟨j, b⟩
              . simp [flip,pairFlip_apply]
              . simp only [Equiv.Perm.mul_apply,Equiv.coe_fn_mk,flip,pairFlip_apply]
                cases f j <;> cases b <;> rfl⟩
         left_inv := fun ⟨g', hg'⟩ => by
           apply Subtype.ext
           apply Equiv.Perm.ext
           rintro ⟨j, b⟩
           apply Prod.ext
           . change (g' (j, false)).1 = (g' (j, b)).1
             cases b
             . rfl
             . have h1 := congrArg (fun q : Equiv.Perm (Fin p × Bool) => q (j, false)) hg'
               simp only [Equiv.Perm.mul_apply,flip,pairFlip_apply,Ķ] at h1
               exact (congrArg Prod.fst h1).symm
           . change xor (g' (j, false)).2 b = (g' (j, b)).2
             cases b
             . simp
             . rw [Bool.xor_true]
               have h1 := congrArg (fun q : Equiv.Perm (Fin p × Bool) => q (j, false)) hg'
               simp only [Equiv.Perm.mul_apply,flip,pairFlip_apply,Ķ] at h1
               exact (congrArg Prod.snd h1).symm
         right_inv := fun ⟨ρ, f⟩ => by
           apply Prod.ext
           . ext j; rfl
           . funext j; simp }
   rw [heq1,heq2,𝔣,𝓧,𝒷, Fintype.card_fun,ĕ,𝒷]
 have horb := card_conjClass_mul_card_centralizer hσ₀_mem
 rw [hcent] at horb
 have hmul : (conjClass (twosPart p)).card * 2 ^ p = (2 * p).factorial / p.factorial := by
   have h1 : ((conjClass (twosPart p)).card * 2 ^ p) * p.factorial = (2 * p).factorial := by linarith
   rw [<- h1,𝔵 _ (𝓆 p)]
 exact_mod_cast hmul
def twinPart (p b : ℕ) (hb1 : 1 <= b) (hbp : b < p) : 𝒢 (2 * p) where
 parts := (p - b + 1) ::ₘ (p - b + 1) ::ₘ 𝓉 (2 * b - 2) 1
 parts_pos := by
   intro a ha
   rcases 𝔢.mp ha with rfl | ha
   . omega
   . rcases 𝔢.mp ha with rfl | ha
     . omega
     . rw [𝔄 ha]; omega
 parts_sum := by simp; omega
lemma twinPart_parts_card {p b : ℕ} (hb1 : 1 <= b) (hbp : b < p) :
   (twinPart p b hb1 hbp).parts.card = 2 * b := by
 simp [twinPart]; omega
lemma twinPart_parts_prod {p b : ℕ} (hb1 : 1 <= b) (hbp : b < p) :
   (twinPart p b hb1 hbp).parts.prod = (p - b + 1) * (p - b + 1) := by
 simp [twinPart]
def twinPerm {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) : Equiv.Perm (Fin n) where
 toFun i :=
   if h1 : i.val < L then
     ⟨(i.val + 1 % L) % L, by have := 𝒴 (i.val + 1 % L) hL0; omega⟩
   else if h2 : i.val < 2 * L then
     ⟨L + (i.val - L + 1 % L) % L, by have := 𝒴 (i.val - L + 1 % L) hL0; omega⟩
   else i
 invFun i :=
   if h1 : i.val < L then
     ⟨(i.val + (L - 1 % L)) % L, by have := 𝒴 (i.val + (L - 1 % L)) hL0; omega⟩
   else if h2 : i.val < 2 * L then
     ⟨L + (i.val - L + (L - 1 % L)) % L,
       by have := 𝒴 (i.val - L + (L - 1 % L)) hL0; omega⟩
   else i
 left_inv i := by
   by_cases h1 : i.val < L
   . have hm : (i.val + 1 % L) % L < L := 𝒴 _ hL0
     simp only [h1,↓reduceDIte,hm]
     exact Fin.ext (mod_add_sub_cancel h1 (𝒴 _ hL0))
   . by_cases h2 : i.val < 2 * L
     . have hm : (i.val - L + 1 % L) % L < L := 𝒴 _ hL0
       have hn1 : ¬ L + (i.val - L + 1 % L) % L < L := by omega
       have hn2 : L + (i.val - L + 1 % L) % L < 2 * L := by omega
       simp only [h1,h2,hn1,hn2,↓reduceDIte,𝓈]
       apply Fin.ext
       dsimp
       rw [mod_add_sub_cancel (by omega : i.val - L < L) (𝒴 _ hL0)]
       omega
     . simp [h1,h2]
 right_inv i := by
   by_cases h1 : i.val < L
   . have hm : (i.val + (L - 1 % L)) % L < L := 𝒴 _ hL0
     simp only [h1,↓reduceDIte,hm]
     exact Fin.ext (mod_sub_add_cancel h1 (𝒴 _ hL0))
   . by_cases h2 : i.val < 2 * L
     . have hm : (i.val - L + (L - 1 % L)) % L < L := 𝒴 _ hL0
       have hn1 : ¬ L + (i.val - L + (L - 1 % L)) % L < L := by omega
       have hn2 : L + (i.val - L + (L - 1 % L)) % L < 2 * L := by omega
       simp only [h1,h2,hn1,hn2,↓reduceDIte,𝓈]
       apply Fin.ext
       dsimp
       rw [mod_sub_add_cancel (by omega : i.val - L < L) (𝒴 _ hL0)]
       omega
     . simp [h1,h2]
lemma tp_first {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) {i : Fin n}
   (h1 : i.val < L) : ((twinPerm hL0 h2L) i).val = (i.val + 1) % L := by
 simp [twinPerm,h1,𝔫]
lemma tp_sec {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) {i : Fin n}
   (h1 : L <= i.val) (h2 : i.val < 2 * L) :
   ((twinPerm hL0 h2L) i).val = L + (i.val - L + 1) % L := by
 have hn1 : ¬ i.val < L := not_lt.mpr h1
 simp [twinPerm,hn1,h2,𝔫]
lemma tp_ge {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) {i : Fin n}
   (h2 : 2 * L <= i.val) : (twinPerm hL0 h2L) i = i := by
 have hn1 : ¬ i.val < L := by omega
 have hn2 : ¬ i.val < 2 * L := by omega
 simp [twinPerm,hn1,hn2]
lemma twinPerm_pow_first {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) (r : ℕ)
   {i : Fin n} (h1 : i.val < L) :
   (((twinPerm hL0 h2L) ^ r) i).val = (i.val + r) % L := by
 induction r with
 | zero => simp [𝒰 h1]
 | succ r ih =>
   rw [pow_succ',Equiv.Perm.mul_apply]
   have hlt : (((twinPerm hL0 h2L) ^ r) i).val < L := by rw [ih]; exact 𝒴 _ hL0
   rw [tp_first hL0 h2L hlt,ih,𝓛,add_assoc]
lemma twinPerm_pow_second {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) (r : ℕ)
   {i : Fin n} (h1 : L <= i.val) (h2 : i.val < 2 * L) :
   (((twinPerm hL0 h2L) ^ r) i).val = L + (i.val - L + r) % L := by
 induction r with
 | zero =>
   simp only [pow_zero,Equiv.Perm.one_apply,add_zero]
   rw [𝒰 (by omega : i.val - L < L)]
   omega
 | succ r ih =>
   rw [pow_succ',Equiv.Perm.mul_apply]
   have hm : (i.val - L + r) % L < L := 𝒴 _ hL0
   have ha : L <= (((twinPerm hL0 h2L) ^ r) i).val := by rw [ih]; omega
   have hb : (((twinPerm hL0 h2L) ^ r) i).val < 2 * L := by rw [ih]; omega
   rw [tp_sec hL0 h2L ha hb,ih,𝓈,𝓛,add_assoc]
lemma twinPerm_pow_ge {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) (r : ℕ)
   {i : Fin n} (h2 : 2 * L <= i.val) :
   ((twinPerm hL0 h2L) ^ r) i = i := by
 induction r with
 | zero => simp
 | succ r ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,tp_ge hL0 h2L h2]
def sCyc {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) : Equiv.Perm (Fin n) where
 toFun i :=
   if L <= i.val /\ i.val < 2 * L then
     ⟨L + (i.val - L + 1 % L) % L, by have := 𝒴 (i.val - L + 1 % L) hL0; omega⟩
   else i
 invFun i :=
   if L <= i.val /\ i.val < 2 * L then
     ⟨L + (i.val - L + (L - 1 % L)) % L,
       by have := 𝒴 (i.val - L + (L - 1 % L)) hL0; omega⟩
   else i
 left_inv i := by
   dsimp only
   by_cases h1 : L <= i.val /\ i.val < 2 * L
   . have hm : (i.val - L + 1 % L) % L < L := 𝒴 _ hL0
     have h1' : L <= L + (i.val - L + 1 % L) % L /\ L + (i.val - L + 1 % L) % L < 2 * L := by omega
     rw [if_pos h1,if_pos h1']
     apply Fin.ext
     dsimp only
     rw [𝓈,mod_add_sub_cancel (by omega : i.val - L < L) (𝒴 _ hL0)]
     omega
   . rw [if_neg h1,if_neg h1]
 right_inv i := by
   dsimp only
   by_cases h1 : L <= i.val /\ i.val < 2 * L
   . have hm : (i.val - L + (L - 1 % L)) % L < L := 𝒴 _ hL0
     have h1' : L <= L + (i.val - L + (L - 1 % L)) % L /\ L + (i.val - L + (L - 1 % L)) % L < 2 * L := by omega
     rw [if_pos h1,if_pos h1']
     apply Fin.ext
     dsimp only
     rw [𝓈,mod_sub_add_cancel (by omega : i.val - L < L) (𝒴 _ hL0)]
     omega
   . rw [if_neg h1,if_neg h1]
lemma secondCycle_apply_mem {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n)
   {i : Fin n} (h : L <= i.val /\ i.val < 2 * L) :
   ((sCyc hL0 h2L) i).val = L + (i.val - L + 1) % L := by
 change (if L <= i.val /\ i.val < 2 * L then _ else i).val = _
 rw [if_pos h]
 dsimp only
 rw [𝔫,ė,<- 𝔫]
lemma secondCycle_apply_not_mem {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n)
   {i : Fin n} (h : ¬ (L <= i.val /\ i.val < 2 * L)) :
   (sCyc hL0 h2L) i = i := by
 change (if L <= i.val /\ i.val < 2 * L then _ else i) = i
 rw [if_neg h]
lemma secondCycle_pow {n L : ℕ} (hL0 : 0 < L) (h2L : 2 * L <= n) (r : ℕ)
   {i : Fin n} (h1 : L <= i.val) (h2 : i.val < 2 * L) :
   (((sCyc hL0 h2L) ^ r) i).val = L + (i.val - L + r) % L := by
 induction r with
 | zero =>
   simp only [pow_zero,Equiv.Perm.one_apply,add_zero]
   rw [𝒰 (by omega : i.val - L < L)]
   omega
 | succ r ih =>
   rw [pow_succ',Equiv.Perm.mul_apply]
   have hm : (i.val - L + r) % L < L := 𝒴 _ hL0
   have hcond : L <= (((sCyc hL0 h2L) ^ r) i).val ∧
       (((sCyc hL0 h2L) ^ r) i).val < 2 * L := by rw [ih]; omega
   rw [secondCycle_apply_mem hL0 h2L hcond,ih,𝓈,𝓛, add_assoc]
lemma twinPart_coeff {p b : ℕ} (hb1 : 1 <= b) (hbp : b < p) :
   (Q_u (twinPart p b hb1 hbp)).coeff (2 * b - 1) = (((2 * p).factorial / (2 * (2 * b - 2).factorial) : ℕ) : ℤ) := by
 have hn : 1 <= 2 * p := by omega
 have hcard : (twinPart p b hb1 hbp).parts.card - 1 = 2 * b - 1 := by rw [twinPart_parts_card]
 have hQ := Q_u_coeff_parts_card_sub_one hn (twinPart p b hb1 hbp)
 rw [hcard,twinPart_parts_prod] at hQ
 rw [hQ]
 let L := p - b + 1
 have hL2 : 2 <= L := by omega
 have hL0 : 0 < L := by omega
 have h2L : 2 * L <= 2 * p := by omega
 let σ₀ : Equiv.Perm (Fin (2 * p)) := twinPerm hL0 h2L
 let c₁ : Equiv.Perm (Fin (2 * p)) := pCyc hL0 (by omega)
 let c₂ : Equiv.Perm (Fin (2 * p)) := sCyc hL0 h2L
 have hc1_supp : c₁.support = prefS (2 * p) L := by
   ext i
   simp only [Equiv.Perm.mem_support,prefS,𝒝,𝒣,true_and]
   by_cases hi : i.val < L
   . simp only [hi,iff_true]
     intro heq
     have hv := congrArg Fin.val heq
     rw [pc_lt hL0 (by omega) hi] at hv
     by_cases hi1 : i.val + 1 < L
     . rw [𝒰 hi1] at hv; omega
     . have hiL : i.val + 1 = L := by omega
       rw [hiL,𝔰] at hv; omega
   . simp [c₁,hi,pc_ge hL0 (by omega) hi]
 have hc2_supp : c₂.support = 𝒧.filter (fun i : Fin (2 * p) => L <= i.val /\ i.val < 2 * L) := by
   ext i
   simp only [Equiv.Perm.mem_support,𝒝,𝒣,true_and]
   by_cases hi : L <= i.val /\ i.val < 2 * L
   . simp only [hi,and_self,iff_true]
     intro heq
     have hv := congrArg Fin.val heq
     rw [secondCycle_apply_mem hL0 h2L hi] at hv
     by_cases hi1 : i.val - L + 1 < L
     . rw [𝒰 hi1] at hv; omega
     . have hiL : i.val - L + 1 = L := by omega
       rw [hiL,𝔰] at hv; omega
   . simp [c₂,hi,secondCycle_apply_not_mem hL0 h2L hi]
 have hc1_card : c₁.support.card = L := by rw [hc1_supp,card_prefixFinset (by omega)]
 have hc2_card : c₂.support.card = L := by
   rw [hc2_supp]
   have hbij : 𝒧.filter (fun i : Fin (2 * p) => L <= i.val /\ i.val < 2 * L) = (𝒧 : Finset (Fin L)).image (fun j : Fin L => ⟨L + j.val, by omega⟩) := by
     ext i
     simp only [𝒝,𝒣,true_and,𝒩]
     constructor
     . intro hi; exact ⟨⟨i.val - L, by omega⟩, Fin.ext (by dsimp; omega)⟩
     . rintro ⟨j, rfl⟩; dsimp; omega
   rw [hbij,𝒽]
   . simp
   . intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
 have hc1_cyc : c₁.IsCycle := by
   refine ⟨⟨0, by omega⟩, ?_, ?_⟩
   . exact Equiv.Perm.mem_support.mp (by rw [hc1_supp]; simp [prefS,hL0])
   . intro y hy
     have hylt : y.val < L := by
       have := hc1_supp ▸ Equiv.Perm.mem_support.mpr hy
       simpa [prefS] using this
     refine ⟨(y.val : ℤ), ?_⟩
     rw [zpow_natCast]
     ext
     rw [pc_pow_lt hL0 (by omega) y.val (by omega)]
     simp [𝒰 hylt]
 have hc2_cyc : c₂.IsCycle := by
   refine ⟨⟨L, by omega⟩, ?_, ?_⟩
   . exact Equiv.Perm.mem_support.mp (by rw [hc2_supp]; simp; omega)
   . intro y hy
     have hyc : L <= y.val /\ y.val < 2 * L := by
       have := hc2_supp ▸ Equiv.Perm.mem_support.mpr hy
       simpa using this
     refine ⟨((y.val - L : ℕ) : ℤ), ?_⟩
     rw [zpow_natCast]
     ext
     rw [secondCycle_pow hL0 h2L (y.val - L) (le_refl L) (by dsimp; omega)]
     simp only [ľ,zero_add]
     rw [𝒰 (by omega : y.val - L < L)]
     omega
 have hc1_mem : c₁ ∈ σ₀.cycleFactorsFinset := by
   rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
   refine ⟨hc1_cyc, ?_⟩
   intro a ha
   have halt : a.val < L := by
     have := hc1_supp ▸ ha
     simpa [prefS] using this
   ext
   rw [tp_first hL0 h2L halt,pc_lt hL0 (by omega) halt]
 have hc2_mem : c₂ ∈ σ₀.cycleFactorsFinset := by
   rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
   refine ⟨hc2_cyc, ?_⟩
   intro a ha
   have hac : L <= a.val /\ a.val < 2 * L := by
     have := hc2_supp ▸ ha
     simpa using this
   ext
   rw [tp_sec hL0 h2L hac.1 hac.2,secondCycle_apply_mem hL0 h2L hac]
 have hc12_ne : c₁ ≠ c₂ := by
   intro heq
   have h0 : (⟨0, by omega⟩ : Fin (2 * p)) ∈ c₁.support := by rw [hc1_supp]; simp [prefS,hL0]
   rw [heq,hc2_supp] at h0
   simp at h0
 have hσ₀_supp : σ₀.support = prefS (2 * p) (2 * L) := by
   ext i
   simp only [Equiv.Perm.mem_support,prefS,𝒝,𝒣,true_and]
   by_cases h1 : i.val < L
   . have hi : i.val < 2 * L := by omega
     simp only [hi,iff_true]
     intro heq
     have hv := congrArg Fin.val heq
     rw [tp_first hL0 h2L h1] at hv
     by_cases hi1 : i.val + 1 < L
     . rw [𝒰 hi1] at hv; omega
     . have hiL : i.val + 1 = L := by omega
       rw [hiL,𝔰] at hv; omega
   . by_cases h2 : i.val < 2 * L
     . simp only [h2,iff_true]
       intro heq
       have hv := congrArg Fin.val heq
       rw [tp_sec hL0 h2L (by omega) h2] at hv
       by_cases hi1 : i.val - L + 1 < L
       . rw [𝒰 hi1] at hv; omega
       . have hiL : i.val - L + 1 = L := by omega
         rw [hiL,𝔰] at hv; omega
     . simp [σ₀,h2,tp_ge hL0 h2L (by omega : 2 * L <= i.val)]
 have hcf : σ₀.cycleFactorsFinset = {c₁, c₂} := by
   ext τ
   simp only [𝓁,𝒳]
   constructor
   . intro hτ
     have hpos : 0 < τ.support.card := lt_of_lt_of_le (by omega)
         (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1.two_le_card_support
     obtain ⟨x, hx⟩ := 𝕞.mp hpos
     have hxσ : x.val < 2 * L := by
       have hmem := Equiv.Perm.mem_cycleFactorsFinset_support_le hτ hx
       rw [hσ₀_supp] at hmem
       simpa [prefS] using hmem
     by_cases hx1 : x.val < L
     . left
       by_contra hne
       have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ₀ hτ hc1_mem hne
       have hx1' : x ∈ c₁.support := by rw [hc1_supp]; simp [prefS,hx1]
       rcases hdisj x with h | h
       . exact (Equiv.Perm.mem_support.mp hx) h
       . exact (Equiv.Perm.mem_support.mp hx1') h
     . right
       by_contra hne
       have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ₀ hτ hc2_mem hne
       have hx2' : x ∈ c₂.support := by rw [hc2_supp]; simp; omega
       rcases hdisj x with h | h
       . exact (Equiv.Perm.mem_support.mp hx) h
       . exact (Equiv.Perm.mem_support.mp hx2') h
   . rintro (rfl | rfl)
     . exact hc1_mem
     . exact hc2_mem
 have hσ₀_mem : σ₀ ∈ conjClass (twinPart p b hb1 hbp) := by
   rw [mem_conjClass_iff_cycleType,Equiv.Perm.cycleType_def,hcf]
   have hval : ({c₁, c₂} : Finset (Equiv.Perm (Fin (2 * p)))).val = c₁ ::ₘ {c₂} := by
     have hunion : ({c₁, c₂} : Finset (Equiv.Perm (Fin (2 * p)))) = {c₁} ∪ {c₂} := by ext x; simp
     rw [hunion,finset_union_val_of_disjoint (𝖓.mpr hc12_ne)]
     rfl
   rw [hval]
   simp only [𝓔,Multiset.map_singleton,𝔔,hc1_card,hc2_card]
   have hfilt : (twinPart p b hb1 hbp).parts.filter (2 <= ·) = L ::ₘ {L} := by
     simp only [twinPart,𝕡]
     have hLge : 2 <= p - b + 1 := hL2
     simp only [hLge,↓reduceIte]
     rw [multiset_filter_replicate_one_two_le]
     rfl
   exact hfilt.symm
 have hcent : 𝒪 {g : Equiv.Perm (Fin (2 * p)) // g * σ₀ = σ₀ * g} = 2 * L * L * (2 * b - 2).factorial := by
   let x₀ : Fin (2 * p) := ⟨0, by omega⟩
   let x₁ : Fin (2 * p) := ⟨L, by omega⟩
   have hgx_lt : ∀ {g : Equiv.Perm (Fin (2 * p))}, g * σ₀ = σ₀ * g →
       ∀ {x : Fin (2 * p)}, x.val < 2 * L -> (g x).val < 2 * L := by
     intro g hg x hx
     have hne : σ₀ x ≠ x := Equiv.Perm.mem_support.mp (by rw [hσ₀_supp]; simp [prefS,hx])
     have hgne : σ₀ (g x) ≠ g x := by
       intro heq
       have hmul := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x) hg
       simp only [Equiv.Perm.mul_apply] at hmul
       exact hne (g.injective (hmul.trans heq))
     have hmem : g x ∈ prefS (2 * p) (2 * L) := hσ₀_supp ▸ Equiv.Perm.mem_support.mpr hgne
     simpa [prefS] using hmem
   have hgx_diff_block : ∀ {g : Equiv.Perm (Fin (2 * p))}, g * σ₀ = σ₀ * g →
       (L <= (g x₁).val ↔ ¬ L <= (g x₀).val) := by
     intro g hg
     have h0lt : (g x₀).val < 2 * L := hgx_lt hg (by dsimp [x₀]; omega)
     have h1lt : (g x₁).val < 2 * L := hgx_lt hg (by dsimp [x₁]; omega)
     have hnot_both_lo : ¬ ((g x₀).val < L /\ (g x₁).val < L) := by
       rintro ⟨hu, hv⟩
       let r := ((g x₁).val + (L - (g x₀).val)) % L
       have hrlt : r < L := 𝒴 _ hL0
       have hcomm_r := Commute.pow_right hg r
       have h1 : g ((σ₀ ^ r) x₀) = (σ₀ ^ r) (g x₀) := by
         have := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x₀) hcomm_r
         simpa [Equiv.Perm.mul_apply] using this
       have hrhs : (σ₀ ^ r) (g x₀) = g x₁ := by
         ext
         rw [twinPerm_pow_first hL0 h2L r hu]
         dsimp [r]
         rw [𝔫,ė,<- 𝔫]
         have hsum : (g x₀).val + ((g x₁).val + (L - (g x₀).val)) = (g x₁).val + L := by omega
         rw [hsum,𝓸,𝒰 hv]
       have hlhs : (σ₀ ^ r) x₀ = ⟨r, by omega⟩ := by
         ext
         rw [twinPerm_pow_first hL0 h2L r (by dsimp [x₀]; omega)]
         simp [x₀,𝒰 hrlt]
       rw [hlhs,hrhs] at h1
       have h2 := congrArg Fin.val (g.injective h1)
       dsimp [x₁] at h2
       omega
     have hnot_both_hi : ¬ (L <= (g x₀).val /\ L <= (g x₁).val) := by
       rintro ⟨hu, hv⟩
       let r := ((g x₁).val - L + (L - ((g x₀).val - L))) % L
       have hrlt : r < L := 𝒴 _ hL0
       have hcomm_r := Commute.pow_right hg r
       have h1 : g ((σ₀ ^ r) x₀) = (σ₀ ^ r) (g x₀) := by
         have := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x₀) hcomm_r
         simpa [Equiv.Perm.mul_apply] using this
       have hrhs : (σ₀ ^ r) (g x₀) = g x₁ := by
         ext
         rw [twinPerm_pow_second hL0 h2L r hu h0lt]
         dsimp [r]
         rw [𝔫,ė,<- 𝔫]
         have hsum : (g x₀).val - L + ((g x₁).val - L + (L - ((g x₀).val - L))) = ((g x₁).val - L) + L := by omega
         rw [hsum,𝓸                ,𝒰                (by omega : (g x₁).val - L < L)]
         omega
       have hlhs : (σ₀ ^ r) x₀ = ⟨r, by omega⟩ := by
         ext
         rw [twinPerm_pow_first hL0 h2L r (by dsimp [x₀]; omega)]
         simp [x₀,𝒰 hrlt]
       rw [hlhs,hrhs] at h1
       have h2 := congrArg Fin.val (g.injective h1)
       dsimp [x₁] at h2
       omega
     omega
   have heq : 𝒪 {g : Equiv.Perm (Fin (2 * p)) // g * σ₀ = σ₀ * g} = 𝒪 (Bool × Fin L × Fin L × Equiv.Perm {x : Fin (2 * p) // 2 * L <= x.val}) := by
     refine 𝒼 ?_
     refine
       { toFun := fun ⟨g, hg⟩ =>
           (decide (L <= (g x₀).val), ⟨(g x₀).val % L, 𝒴 _ hL0⟩, ⟨(g x₁).val % L, 𝒴 _ hL0⟩,
            { toFun := fun ⟨x, hx⟩ => ⟨g x, by
                 by_contra hlt
                 push Not at hlt
                 have hgx : σ₀ (g x) ≠ g x := Equiv.Perm.mem_support.mp (by rw [hσ₀_supp]; simp [prefS,hlt])
                 have hxfix : σ₀ x = x := tp_ge hL0 h2L hx
                 have hmul := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x) hg
                 simp only [Equiv.Perm.mul_apply] at hmul
                 rw [hxfix] at hmul
                 exact hgx hmul.symm⟩
              invFun := fun ⟨x, hx⟩ => ⟨g.symm x, by
                 by_contra hlt
                 push Not at hlt
                 have hgx : σ₀ (g.symm x) ≠ g.symm x := Equiv.Perm.mem_support.mp (by rw [hσ₀_supp]; simp [prefS,hlt])
                 have hxfix : σ₀ x = x := tp_ge hL0 h2L hx
                 have hginv : g.symm * σ₀ = σ₀ * g.symm := by
                   have h1 : g⁻¹ * σ₀ = σ₀ * g⁻¹ := by
                     calc
                       g⁻¹ * σ₀ = g⁻¹ * (σ₀ * g) * g⁻¹ := by group
                       _ = g⁻¹ * (g * σ₀) * g⁻¹ := by rw [hg]
                       _ = σ₀ * g⁻¹ := by group
                   exact h1
                 have hmul := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x) hginv
                 simp only [Equiv.Perm.mul_apply] at hmul
                 rw [hxfix] at hmul
                 exact hgx hmul.symm⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (g.symm_apply_apply x)
              right_inv := fun ⟨x, _⟩ => Subtype.ext (g.apply_symm_apply x) })
         invFun := fun ⟨sw, a₀, a₁, ρ⟩ =>
           ⟨{ toFun := fun i =>
                 if h1 : i.val < L then
                   ⟨(if sw then L else 0) + (i.val + a₀.val) % L,
                     by have := 𝒴 (i.val + a₀.val) hL0; cases sw <;> simp <;> omega⟩
                 else if h2 : i.val < 2 * L then
                   ⟨(if sw then 0 else L) + (i.val - L + a₁.val) % L,
                     by have := 𝒴 (i.val - L + a₁.val) hL0; cases sw <;> simp <;> omega⟩
                 else (ρ ⟨i, by omega⟩).1
              invFun := fun i =>
                 if h1 : i.val < L then
                   if sw then
                     ⟨L + (i.val + (L - a₁.val)) % L,
                       by have := 𝒴 (i.val + (L - a₁.val)) hL0; omega⟩
                   else
                     ⟨(i.val + (L - a₀.val)) % L,
                       by have := 𝒴 (i.val + (L - a₀.val)) hL0; omega⟩
                 else if h2 : i.val < 2 * L then
                   if sw then
                     ⟨(i.val - L + (L - a₀.val)) % L,
                       by have := 𝒴 (i.val - L + (L - a₀.val)) hL0; omega⟩
                   else
                     ⟨L + (i.val - L + (L - a₁.val)) % L,
                       by have := 𝒴 (i.val - L + (L - a₁.val)) hL0; omega⟩
                 else (ρ.symm ⟨i, by omega⟩).1
              left_inv := fun i => by
                 by_cases h1 : i.val < L
                 . have hm : (i.val + a₀.val) % L < L := 𝒴 _ hL0
                   cases sw
                   . simp only [h1,hm,↓reduceDIte,𝓿,↓reduceIte,zero_add]
                     exact Fin.ext (mod_add_sub_cancel h1 a₀.isLt)
                   . have hn1 : ¬ L + (i.val + a₀.val) % L < L := by omega
                     have hn2 : L + (i.val + a₀.val) % L < 2 * L := by omega
                     simp only [h1,hn1,hn2,↓reduceDIte,↓reduceIte,𝓈]
                     exact Fin.ext (mod_add_sub_cancel h1 a₀.isLt)
                 . by_cases h2 : i.val < 2 * L
                   . have hm : (i.val - L + a₁.val) % L < L := 𝒴 _ hL0
                     cases sw
                     . have hn1 : ¬ L + (i.val - L + a₁.val) % L < L := by omega
                       have hn2 : L + (i.val - L + a₁.val) % L < 2 * L := by omega
                       simp only [h1,h2,hn1,hn2,↓reduceDIte,𝓿,↓reduceIte, 𝓈]
                       apply Fin.ext; dsimp
                       rw [mod_add_sub_cancel (by omega : i.val - L < L) a₁.isLt]; omega
                     . simp only [h1,h2,hm,↓reduceDIte,↓reduceIte,zero_add]
                       apply Fin.ext; dsimp
                       rw [mod_add_sub_cancel (by omega : i.val - L < L) a₁.isLt]; omega
                   . have hge := (ρ ⟨i, by omega⟩).2
                     have hn1 : ¬ (ρ ⟨i, by omega⟩).1.val < L := by omega
                     have hn2 : ¬ (ρ ⟨i, by omega⟩).1.val < 2 * L := by omega
                     simp [h1,h2,hn1,hn2]
              right_inv := fun i => by
                 by_cases h1 : i.val < L
                 . cases sw
                   . have hm : (i.val + (L - a₀.val)) % L < L := 𝒴 _ hL0
                     simp only [h1,hm,↓reduceDIte,𝓿,↓reduceIte,zero_add]
                     exact Fin.ext (mod_sub_add_cancel h1 a₀.isLt)
                   . have hm : (i.val + (L - a₁.val)) % L < L := 𝒴 _ hL0
                     have hn1 : ¬ L + (i.val + (L - a₁.val)) % L < L := by omega
                     have hn2 : L + (i.val + (L - a₁.val)) % L < 2 * L := by omega
                     simp only [h1,hn1,hn2,↓reduceDIte,↓reduceIte,zero_add, 𝓈]
                     exact Fin.ext (mod_sub_add_cancel h1 a₁.isLt)
                 . by_cases h2 : i.val < 2 * L
                   . cases sw
                     . have hm : (i.val - L + (L - a₁.val)) % L < L := 𝒴 _ hL0
                       have hn1 : ¬ L + (i.val - L + (L - a₁.val)) % L < L := by omega
                       have hn2 : L + (i.val - L + (L - a₁.val)) % L < 2 * L := by omega
                       simp only [h1,h2,hn1,hn2,↓reduceDIte,𝓿,↓reduceIte, 𝓈]
                       apply Fin.ext; dsimp
                       rw [mod_sub_add_cancel (by omega : i.val - L < L) a₁.isLt]; omega
                     . have hm : (i.val - L + (L - a₀.val)) % L < L := 𝒴 _ hL0
                       simp only [h1,h2,hm,↓reduceDIte,↓reduceIte]
                       apply Fin.ext; dsimp
                       rw [mod_sub_add_cancel (by omega : i.val - L < L) a₀.isLt]; omega
                   . have hge := (ρ.symm ⟨i, by omega⟩).2
                     have hn1 : ¬ (ρ.symm ⟨i, by omega⟩).1.val < L := by omega
                     have hn2 : ¬ (ρ.symm ⟨i, by omega⟩).1.val < 2 * L := by omega
                     simp [h1,h2,hn1,hn2] },
            by
              ext i
              simp only [Equiv.Perm.mul_apply,Equiv.coe_fn_mk]
              by_cases h1 : i.val < L
              . have hσ1 : (σ₀ i).val < L := by
                  rw [tp_first hL0 h2L h1]; exact 𝒴 _ hL0
                have hm : (i.val + a₀.val) % L < L := 𝒴 _ hL0
                simp only [h1,hσ1,↓reduceDIte]
                cases sw
                . simp only [𝓿,↓reduceIte,zero_add]
                  rw [tp_first hL0 h2L h1,tp_first hL0 h2L hm, 𝓛,𝓛]
                  congr 1; ring
                . simp only [↓reduceIte]
                  rw [tp_first hL0 h2L h1, tp_sec hL0 h2L (by dsimp; omega) (by dsimp; omega), 𝓈,𝓛,𝓛]
                  congr 2; ring
              . by_cases h2 : i.val < 2 * L
                . have hσ1 : ¬ (σ₀ i).val < L := by
                    rw [tp_sec hL0 h2L (by omega) h2]; omega
                  have hσ2 : (σ₀ i).val < 2 * L := by
                    rw [tp_sec hL0 h2L (by omega) h2]
                    have := 𝒴 (i.val - L + 1) hL0; omega
                  have hm : (i.val - L + a₁.val) % L < L := 𝒴 _ hL0
                  simp only [h1,h2,hσ1,hσ2,↓reduceDIte]
                  cases sw
                  . simp only [𝓿,↓reduceIte]
                    rw [tp_sec hL0 h2L (by omega) h2, tp_sec hL0 h2L (by dsimp; omega) (by dsimp; omega), 𝓈,𝓈, 𝓛,𝓛]
                    congr 2; ring
                  . simp only [↓reduceIte,zero_add]
                    rw [tp_sec hL0 h2L (by omega) h2, tp_first hL0 h2L hm, 𝓈,𝓛,𝓛]
                    congr 1; ring
                . have hge := (ρ ⟨i, by omega⟩).2
                  rw [tp_ge hL0 h2L (by omega),dif_neg h1,dif_neg h2, tp_ge hL0 h2L hge]⟩
         left_inv := fun ⟨g, hg⟩ => by
           apply Subtype.ext
           ext i
           simp only [Equiv.coe_fn_mk]
           have h0lt : (g x₀).val < 2 * L := hgx_lt hg (by dsimp [x₀]; omega)
           have h1lt : (g x₁).val < 2 * L := hgx_lt hg (by dsimp [x₁]; omega)
           have hdiff := hgx_diff_block hg
           by_cases hi1 : i.val < L
           . simp only [hi1,↓reduceDIte]
             have hcomm_i := Commute.pow_right hg i.val
             have hgi : g ((σ₀ ^ i.val) x₀) = (σ₀ ^ i.val) (g x₀) := by
               have := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x₀) hcomm_i
               simpa [Equiv.Perm.mul_apply] using this
             have hpow0 : (σ₀ ^ i.val) x₀ = i := by
               ext
               rw [twinPerm_pow_first hL0 h2L i.val (by dsimp [x₀]; omega)]
               simp [x₀,𝒰 hi1]
             rw [hpow0] at hgi
             rw [hgi]
             by_cases hsw : L <= (g x₀).val
             . simp only [hsw,decide_true,↓reduceIte]
               rw [twinPerm_pow_second hL0 h2L i.val hsw h0lt]
               have hmod : (g x₀).val % L = (g x₀).val - L := by
                 have h1 : (g x₀).val = ((g x₀).val - L) + L := by omega
                 conv_lhs => rw [h1]
                 rw [𝓸,𝒰 (by omega)]
               rw [hmod,add_comm i.val ((g x₀).val - L)]
             . simp only [hsw,decide_false,𝓿,↓reduceIte,zero_add]
               rw [twinPerm_pow_first hL0 h2L i.val (by omega), 𝒰 (by omega : (g x₀).val < L),add_comm]
           . by_cases hi2 : i.val < 2 * L
             . simp only [hi1,hi2,↓reduceDIte]
               have hcomm_i := Commute.pow_right hg (i.val - L)
               have hgi : g ((σ₀ ^ (i.val - L)) x₁) = (σ₀ ^ (i.val - L)) (g x₁) := by
                 have := congrArg (fun q : Equiv.Perm (Fin (2 * p)) => q x₁) hcomm_i
                 simpa [Equiv.Perm.mul_apply] using this
               have hpow1 : (σ₀ ^ (i.val - L)) x₁ = i := by
                 ext
                 rw [twinPerm_pow_second hL0 h2L (i.val - L) (le_refl L) (by dsimp [x₁]; omega)]
                 simp only [x₁,ľ,zero_add]
                 rw [𝒰 (by omega : i.val - L < L)]
                 omega
               rw [hpow1] at hgi
               rw [hgi]
               by_cases hsw : L <= (g x₀).val
               . have h1lo : (g x₁).val < L := by omega
                 simp only [hsw,decide_true,↓reduceIte,zero_add]
                 rw [twinPerm_pow_first hL0 h2L (i.val - L) h1lo, 𝒰 h1lo,add_comm]
               . have h1hi : L <= (g x₁).val := by omega
                 simp only [hsw,decide_false,𝓿,↓reduceIte]
                 rw [twinPerm_pow_second hL0 h2L (i.val - L) h1hi h1lt]
                 have hmod : (g x₁).val % L = (g x₁).val - L := by
                   have h1 : (g x₁).val = ((g x₁).val - L) + L := by omega
                   conv_lhs => rw [h1]
                   rw [𝓸,𝒰 (by omega)]
                 rw [hmod,add_comm (i.val - L) ((g x₁).val - L)]
             . simp [hi1,hi2]
         right_inv := fun ⟨sw, a₀, a₁, ρ⟩ => by
           apply Prod.ext
           . cases sw
             . simp [x₀,hL0,𝒰 a₀.isLt,not_le.mpr a₀.isLt]
             . simp [x₀,hL0,𝒰 a₀.isLt]
           . apply Prod.ext
             . apply Fin.ext
               cases sw
               . simp [x₀,hL0,𝒰 a₀.isLt]
               . simp [x₀,hL0,𝒰 a₀.isLt]
             . apply Prod.ext
               . apply Fin.ext
                 have h2 : x₁.val < 2 * L := by simp [x₁]; omega
                 cases sw
                 . simp [x₁,h2,𝒰 a₁.isLt]
                 . simp [x₁,h2,𝒰 a₁.isLt]
               . ext ⟨x, hx⟩
                 have hn1 : ¬ x.val < L := by omega
                 have hn2 : ¬ x.val < 2 * L := by omega
                 simp [hn1,hn2] }
   rw [heq,𝔣,𝔣,𝔣, ĕ,𝒷,𝓧]
   have hcard_ge : 𝒪 {x : Fin (2 * p) // 2 * L <= x.val} = 2 * b - 2 := by
     have h1 : 𝒪 {x : Fin (2 * p) // 2 * L <= x.val} = 𝒪 {x : Fin (2 * p) // x ∉ prefS (2 * p) (2 * L)} := by
       refine 𝒼 ?_
       exact
         { toFun := fun ⟨x, hx⟩ => ⟨x, by simp [prefS]; omega⟩
           invFun := fun ⟨x, hx⟩ => ⟨x, by simp [prefS] at hx; omega⟩
           left_inv := fun ⟨_, _⟩ => rfl
           right_inv := fun ⟨_, _⟩ => rfl }
     rw [h1,𝔧,𝒷,𝓭, card_prefixFinset h2L]
     omega
   rw [hcard_ge]
   ring
 have horb := card_conjClass_mul_card_centralizer hσ₀_mem
 rw [hcent] at horb
 have hmul : (conjClass (twinPart p b hb1 hbp)).card * (L * L) = (2 * p).factorial / (2 * (2 * b - 2).factorial) := by
   have h1 : ((conjClass (twinPart p b hb1 hbp)).card * (L * L)) * (2 * (2 * b - 2).factorial) = (2 * p).factorial := by linarith
   have hpos : 0 < 2 * (2 * b - 2).factorial := 𝕗           (by omega) (𝓆                 _)
   rw [<- h1,𝔵 _ hpos]
 exact_mod_cast hmul
noncomputable def Q_vec (n : ℕ) (μ : 𝒢 n) : Fin n -> ℤ :=
 fun s => (Q_u μ).coeff s.val
noncomputable def spanC (n : ℕ) : Submodule ℤ (Fin n -> ℤ) := Submodule.span ℤ (𝓹 (Q_vec n))
lemma Q_vec_mem_spanC (n : ℕ) (μ : 𝒢 n) : Q_vec n μ ∈ spanC n := Submodule.subset_span ⟨μ, rfl⟩
lemma gScale_dvd_of_mem_spanC {n : ℕ} (hn : 2 <= n) {v : Fin n -> ℤ} (hv : v ∈ spanC n)
   (s : Fin n) : (gScale n s.val : ℤ) ∣ v s := by
 refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
 . rintro _ ⟨μ, rfl⟩
   exact gScale_dvd_Q_u_coeff hn μ s.val s.isLt
 . simp
 . intro x y _ _ hx hy
   exact dvd_add hx hy
 . intro a x _ hx
   exact dvd_mul_of_dvd_right hx a
lemma sg_mem_spanC {n : ℕ} (hn : 2 <= n)
   (hgen : ∀ s : Fin n, ∃ v ∈ spanC n, (∀ j : Fin n, j < s -> v j = 0) /\ v s = (gScale n s.val : ℤ)) :
   ∀ s : Fin n, Pi.single s (gScale n s.val : ℤ) ∈ spanC n := by
 have hind : ∀ d : ℕ, ∀ s : Fin n, n - 1 - s.val = d →
     Pi.single s (gScale n s.val : ℤ) ∈ spanC n := by
   intro d
   induction d using Nat.strong_induction_on with
   | h d ih =>
     intro s hs
     obtain ⟨v, hv_mem, hv_lt, hv_eq⟩ := hgen s
     let higher := 𝒧.filter fun j : Fin n => s < j
     let w : Fin n -> ℤ := v - ∑ j ∈ higher, (v j / (gScale n j.val : ℤ)) • Pi.single j (gScale n j.val : ℤ)
     have hw_mem : w ∈ spanC n := by
       apply Submodule.sub_mem _ hv_mem
       apply Submodule.sum_mem
       intro j hj
       have hlt : s < j := (𝒝.mp hj).2
       have hdj : n - 1 - j.val < d := by
         have := s.isLt
         have := j.isLt
         have : s.val < j.val := hlt
         omega
       exact Submodule.smul_mem _ _ (ih (n - 1 - j.val) hdj j rfl)
     have hw_eq : w = Pi.single s (gScale n s.val : ℤ) := by
       ext k
       simp only [w,Pi.sub_apply,Ġ,Pi.smul_apply,smul_eq_mul]
       rcases lt_trichotomy k s with hks | rfl | hsk
       . have hsum0 : ∑ j ∈ higher, (v j / (gScale n j.val : ℤ)) * Pi.single (M := fun _ : Fin n => ℤ) j (gScale n j.val : ℤ) k = 0 := by
           apply 𝒬
           intro j hj
           have hsj : s < j := (𝒝.mp hj).2
           have hkj : k ≠ j := ne_of_lt (lt_trans hks hsj)
           simp [Pi.single_eq_of_ne hkj]
         rw [hv_lt k hks,hsum0,sub_zero,Pi.single_eq_of_ne (ne_of_lt hks)]
       . have hsum0 : ∑ j ∈ higher, (v j / (gScale n j.val : ℤ)) * Pi.single (M := fun _ : Fin n => ℤ) j (gScale n j.val : ℤ) k = 0 := by
           apply 𝒬
           intro j hj
           have hkj : k ≠ j := ne_of_lt (𝒝.mp hj).2
           simp [Pi.single_eq_of_ne hkj]
         rw [hv_eq,hsum0,sub_zero,Pi.single_eq_same]
       . have hkmem : k ∈ higher := 𝒝.mpr ⟨𝒣 k, hsk⟩
         rw [𝒦 k]
         . rw [Pi.single_eq_same,𝓪 (gScale_dvd_of_mem_spanC hn hv_mem k), sub_self,Pi.single_eq_of_ne (ne_of_gt hsk)]
         . intro j _ hjk
           simp [Pi.single_eq_of_ne (Ne.symm hjk)]
         . intro hnot; exact False.elim (hnot hkmem)
     rw [<- hw_eq]
     exact hw_mem
 intro s
 exact hind (n - 1 - s.val) s rfl
lemma exists_C_basis_of_gen {n : ℕ} (hn : 2 <= n)
   (hgen : ∀ s : Fin n, ∃ v ∈ spanC n, (∀ j : Fin n, j < s -> v j = 0) /\ v s = (gScale n s.val : ℤ)) :
   ∃ (R₂ : Matrix (Fin n) (𝒢 n) ℤ)
     (L₂ : Matrix (𝒢 n) (Fin n) ℤ),
     R₂ * C_mat n = B₂_mat n ∧
     L₂ * B₂_mat n = C_mat n ∧
     (B₂_mat n).det ≠ 0 := by
 have hsingle := sg_mem_spanC hn hgen
 have hex : ∀ s : Fin n, ∃ r : 𝒢 n -> ℤ, ∑ μ : 𝒢 n, r μ • Q_vec n μ = Pi.single s (gScale n s.val : ℤ) := by
   intro s
   obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hsingle s)
   refine ⟨fun μ => c μ, ?_⟩
   rw [<- hc]
   exact (Finsupp.sum_fintype c (fun μ a => a • Q_vec n μ) (fun _ => zero_smul ℤ _)).symm
 choose r hr using hex
 let R₂ : Matrix (Fin n) (𝒢 n) ℤ := 𝒿 fun s μ => r s μ
 let L₂ : Matrix (𝒢 n) (Fin n) ℤ := 𝒿 fun μ s => (Q_u μ).coeff s.val / (gScale n s.val : ℤ)
 refine ⟨R₂, L₂, ?_, ?_, det_B₂_mat_ne_zero n⟩
 . ext s k
   rw [𝒨]
   simp only [R₂,𝒤]
   have hC : ∀ μ : 𝒢 n, C_mat n μ k = ∑ j : Fin n, Q_vec n μ j * (𝒜 j.val k.val : ℤ) :=
     fun μ => C_mat_eq_sum_Q_u (by omega) μ k
   simp_rw [hC,𝓍]
   rw [𝔛]
   have hinner : ∀ j : Fin n, ∑ μ : 𝒢 n, r s μ * (Q_vec n μ j * (𝒜 j.val k.val : ℤ)) = (Pi.single (M := fun _ : Fin n => ℤ) s (gScale n s.val : ℤ) j) * (𝒜 j.val k.val : ℤ) := by
     intro j
     have h1 : ∑ μ : 𝒢 n, r s μ * (Q_vec n μ j * (𝒜 j.val k.val : ℤ)) = (∑ μ : 𝒢 n, r s μ * Q_vec n μ j) * (𝒜 j.val k.val : ℤ) := by
       rw [𝔊]
       apply 𝒠 rfl
       intro μ _
       ring
     rw [h1]
     congr 1
     have h2 := congrFun (hr s) j
     simpa [Ġ,Pi.smul_apply,smul_eq_mul] using h2
   simp_rw [hinner]
   rw [𝒦 s]
   . simp [B₂_mat]
   . intro j _ hjs
     simp [Pi.single_eq_of_ne hjs]
   . intro hnot; exact False.elim (hnot (𝒣 s))
 . ext μ k
   rw [𝒨]
   simp only [L₂,B₂_mat,𝒤]
   rw [C_mat_eq_sum_Q_u (by omega) μ k]
   apply 𝒠 rfl
   intro s _
   rw [<- mul_assoc,𝓪 (gScale_dvd_Q_u_coeff hn μ s.val s.isLt)]
theorem exists_C_basis_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
   ∃ (R₂ : Matrix (Fin p) (𝒢 p) ℤ)
     (L₂ : Matrix (𝒢 p) (Fin p) ℤ),
     R₂ * C_mat p = B₂_mat p ∧
     L₂ * B₂_mat p = C_mat p ∧
     (B₂_mat p).det ≠ 0 := by
 have _ := hodd
 have hp2 : 2 <= p := hp.two_le
 have hp1 : 1 <= p := by omega
 have hlast_lt : p - 1 < p := by omega
 apply exists_C_basis_of_gen hp2
 intro s
 refine ⟨Q_vec p (hookPart p s.val s.isLt), Q_vec_mem_spanC p _, ?_, ?_⟩
 . intro j hj
   exact Q_u_coeff_lt_parts_card hp1 _ (by rw [hookPart_parts_card]; exact 𝕝 hj)
 . by_cases hlast : s.val = p - 1
   . have hs_eq : s = ⟨p - 1, hlast_lt⟩ := Fin.ext hlast
     subst hs_eq
     dsimp [Q_vec]
     rw [hookPart_coeff_last hp1]
     have hg1 : gScale p (p - 1) = 1 := by
       unfold gScale
       have hsub : p - 1 + 1 = p := by omega
       rw [hsub,Ŀ]
       have hfac : (p - 1).factorial * p = p.factorial := by
         conv_rhs => rw [<- hsub,𝓢,mul_comm]
         rw [hsub]
       rw [hfac,ŀ (𝓆 p)]
     rw [hg1]; rfl
   . have hslt : s.val + 1 < p := by omega
     dsimp [Q_vec]
     rw [hp_coeff_lt hslt]
     have hgcd : Nat.gcd (s.val + 1) p = 1 := by
       have hnotdvd : ¬ p ∣ s.val + 1 := 𝔃 (𝕿 _) hslt
       exact (hp.coprime_iff_not_dvd.mpr hnotdvd).symm.gcd_eq_one
     unfold gScale
     rw [hgcd,mul_one]
theorem exists_C_basis_twice_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
   ∃ (R₂ : Matrix (Fin (2 * p)) (𝒢 (2 * p)) ℤ)
     (L₂ : Matrix (𝒢 (2 * p)) (Fin (2 * p)) ℤ),
     R₂ * C_mat (2 * p) = B₂_mat (2 * p) ∧
     L₂ * B₂_mat (2 * p) = C_mat (2 * p) ∧
     (B₂_mat (2 * p)).det ≠ 0 := by
 have hp3 : 3 <= p := by
   have h2 := hp.two_le
   rcases hodd with ⟨m, hm⟩
   omega
 have hn2 : 2 <= 2 * p := by omega
 have hn1 : 1 <= 2 * p := by omega
 have hlast_lt : 2 * p - 1 < 2 * p := by omega
 have hmid_lt : p - 1 < 2 * p := by omega
 apply exists_C_basis_of_gen hn2
 intro s
 by_cases hlast : s.val = 2 * p - 1
 . have hs_eq : s = ⟨2 * p - 1, hlast_lt⟩ := Fin.ext hlast
   subst hs_eq
   refine ⟨Q_vec (2 * p) (hookPart (2 * p) (2 * p - 1) hlast_lt), Q_vec_mem_spanC (2 * p) _, ?_, ?_⟩
   . intro j hj
     exact Q_u_coeff_lt_parts_card hn1 _ (by rw [hookPart_parts_card]; exact 𝕝 hj)
   . dsimp [Q_vec]
     rw [hookPart_coeff_last hn1]
     have hg1 : gScale (2 * p) (2 * p - 1) = 1 := by
       unfold gScale
       have hsub : 2 * p - 1 + 1 = 2 * p := by omega
       rw [hsub,Ŀ]
       have hfac : (2 * p - 1).factorial * (2 * p) = (2 * p).factorial := by
         conv_rhs => rw [<- hsub,𝓢,mul_comm]
         rw [hsub]
       rw [hfac,ŀ (𝓆 _)]
     rw [hg1]; rfl
 . by_cases hmid : s.val = p - 1
   . have hs_eq : s = ⟨p - 1, hmid_lt⟩ := Fin.ext hmid
     subst hs_eq
     refine ⟨Q_vec (2 * p) (twosPart p), Q_vec_mem_spanC (2 * p) _, ?_, ?_⟩
     . intro j hj
       exact Q_u_coeff_lt_parts_card hn1 _ (by rw [twosPart_parts_card]; omega)
     . dsimp [Q_vec]
       rw [twosPart_coeff (by omega)]
       have hg : gScale (2 * p) (p - 1) = (2 * p).factorial / p.factorial := by
         unfold gScale
         have hsub : p - 1 + 1 = p := by omega
         rw [hsub]
         have hgcd : Nat.gcd p (2 * p) = p := ĵ               ⟨2, by ring⟩
         rw [hgcd]
         have hfac : (p - 1).factorial * p = p.factorial := by
           conv_rhs => rw [<- hsub,𝓢,mul_comm]
           rw [hsub]
         rw [hfac]
       rw [hg]
   . by_cases heven : Even s.val
     . have hslt : s.val + 1 < 2 * p := by omega
       refine ⟨Q_vec (2 * p) (hookPart (2 * p) s.val s.isLt), Q_vec_mem_spanC (2 * p) _, ?_, ?_⟩
       . intro j hj
         exact Q_u_coeff_lt_parts_card hn1 _ (by rw [hookPart_parts_card]; exact 𝕝 hj)
       . dsimp [Q_vec]
         rw [hp_coeff_lt hslt]
         have hgcd : Nat.gcd (s.val + 1) (2 * p) = 1 := by
           apply ę.gcd_eq_one
           rw [Nat.coprime_mul_iff_right]
           constructor
           . rw [Ĳ]
             apply (Nat.Prime.coprime_iff_not_dvd Ĺ).mpr
             rcases heven with ⟨m, hm⟩
             intro hdvd
             rcases hdvd with ⟨q, hq⟩
             omega
           . rw [Ĳ]
             apply hp.coprime_iff_not_dvd.mpr
             intro hdvd
             rcases hdvd with ⟨q, hq⟩
             have hq1 : q = 1 := by nlinarith
             rw [hq1,mul_one] at hq
             omega
         unfold gScale
         rw [hgcd,mul_one]
     . -- Odd s.val, s.val < 2 * p - 1
       have hodd_s : Odd s.val := Nat.not_even_iff_odd.mp heven
       let b := (s.val + 1) / 2
       have hb1 : 1 <= b := by rcases hodd_s with ⟨m, hm⟩; omega
       have hbp : b < p := by rcases hodd_s with ⟨m, hm⟩; omega
       have hs_eq : s.val = 2 * b - 1 := by rcases hodd_s with ⟨m, hm⟩; omega
       have hslt : s.val + 1 < 2 * p := by omega
       let μ₁ := hookPart (2 * p) s.val s.isLt
       let μ₂ := twinPart p b hb1 hbp
       let v : Fin (2 * p) -> ℤ := (b : ℤ) • Q_vec (2 * p) μ₁ - Q_vec (2 * p) μ₂
       refine ⟨v, Submodule.sub_mem _ (Submodule.smul_mem _ _ (Q_vec_mem_spanC _ _))
         (Q_vec_mem_spanC _ _), ?_, ?_⟩
       . intro j hj
         simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Q_vec]
         have h1 : (Q_u μ₁).coeff j.val = 0 := Q_u_coeff_lt_parts_card hn1 μ₁ (by rw [hookPart_parts_card]; exact 𝕝 hj)
         have h2 : (Q_u μ₂).coeff j.val = 0 := Q_u_coeff_lt_parts_card hn1 μ₂ (by
             rw [twinPart_parts_card]
             have : j.val < s.val := hj
             omega)
         rw [h1,h2]; ring
       . simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Q_vec]
         have h1 : (Q_u μ₁).coeff s.val = (((2 * p).factorial / s.val.factorial : ℕ) : ℤ) := hp_coeff_lt hslt
         have h2 : (Q_u μ₂).coeff s.val = (((2 * p).factorial / (2 * (2 * b - 2).factorial) : ℕ) : ℤ) := by
           rw [hs_eq]
           exact twinPart_coeff hb1 hbp
         rw [h1,h2]
         have hgcd : Nat.gcd (s.val + 1) (2 * p) = 2 := by
           have hs1 : s.val + 1 = 2 * b := by omega
           rw [hs1,ı]
           have hbp_gcd : Nat.gcd b p = 1 := (hp.coprime_iff_not_dvd.mpr (𝔃                        (by omega) hbp)).symm.gcd_eq_one
           rw [hbp_gcd,mul_one]
         have hmul_g : gScale (2 * p) s.val * (s.val.factorial * 2) = (2 * p).factorial := by
           have h := gScale_mul_eq_factorial s.isLt
           rw [hgcd] at h
           exact h
         have hdiv1 : (2 * p).factorial / s.val.factorial = 2 * gScale (2 * p) s.val := by
           have h : (2 * gScale (2 * p) s.val) * s.val.factorial = (2 * p).factorial := by linarith
           rw [<- h,𝔵 _ (𝓆 _)]
         have hdiv2 : (2 * p).factorial / (2 * (2 * b - 2).factorial) = (2 * b - 1) * gScale (2 * p) s.val := by
           have hfac : s.val.factorial = (2 * b - 1) * (2 * b - 2).factorial := by
             have hsub : (2 * b - 2) + 1 = s.val := by omega
             conv_lhs => rw [<- hsub,𝓢]
             congr 1; omega
           have h : ((2 * b - 1) * gScale (2 * p) s.val) * (2 * (2 * b - 2).factorial) = (2 * p).factorial := by
             rw [hfac] at hmul_g
             linarith
           have hpos : 0 < 2 * (2 * b - 2).factorial := 𝕗 (by omega) (𝓆 _)
           rw [<- h,𝔵 _ hpos]
         rw [hdiv1,hdiv2]
         have hb_cast : ((2 * b - 1 : ℕ) : ℤ) = 2 * (b : ℤ) - 1 := by omega
         push_cast
         rw [hb_cast]
         ring
end Mod3
namespace Mod4
open Matrix
theorem snfPrime_valid (p : ℕ) (_hp : p.Prime) :
   (∀ x ∈ snfPrime p, 0 < x) /\ (snfPrime p).Pairwise (· ∣ ·) := by
 refine ⟨?_, ?_⟩
 . intro x hx
   simp only [snfPrime,Ļ] at hx
   rcases hx with ⟨k, -, rfl⟩
   by_cases hk : Even k
   . simp only [hk,↓reduceIte]
     exact 𝓆 k
   . simp only [hk,↓reduceIte]
     exact 𝕗 (by decide) (𝓆 k)
 . rw [snfPrime,Ģ]
   refine Č.imp ?_
   intro a b hab
   by_cases ha : Even a <;> by_cases hb : Even b <;> simp only [ha,hb,↓reduceIte]
   . exact 𝓋 (le_of_lt hab)
   . exact dvd_mul_of_dvd_right (𝓋 (le_of_lt hab)) 2
   . have h2 : 2 ∣ a + 1 := by
       rw [𝓶] at ha
       omega
     calc 2 * a.factorial ∣ (a + 1) * a.factorial := Nat.mul_dvd_mul_right h2 _
       _ = (a + 1).factorial := (𝓢 a).symm
       _ ∣ b.factorial := 𝓋 (𝔺 hab)
   . exact ě 2 (𝓋 (le_of_lt hab))
theorem snfTwicePrime_valid (p : ℕ) (_hp : p.Prime) :
   (∀ x ∈ snfTwicePrime p, 0 < x) /\ (snfTwicePrime p).Pairwise (· ∣ ·) := by
 refine ⟨?_, ?_⟩
 . intro x hx
   simp only [snfTwicePrime,Ļ] at hx
   rcases hx with ⟨k, -, rfl⟩
   by_cases hk : k = p <;> simp only [hk,↓reduceIte] <;> exact 𝓆 _
 . rw [snfTwicePrime,Ģ]
   refine Č.imp ?_
   intro a b hab
   by_cases ha : a = p <;> by_cases hb : b = p <;> simp only [ha,hb,↓reduceIte]
   . omega
   . exact 𝓋 (by omega)
   . exact 𝓋 (by omega)
   . exact 𝓋 (by omega)
lemma gScale_mul_dvd (n s : ℕ) (hs : s < n) :
   s.factorial * Nat.gcd (s + 1) n ∣ n.factorial := by
 have h1 : s.factorial * Nat.gcd (s + 1) n ∣ s.factorial * (s + 1) := ě _ (𝔗 _ _)
 have h2 : s.factorial * (s + 1) = (s + 1).factorial := by rw [𝓢,mul_comm]
 exact h1.trans (h2 ▸ 𝓋 hs)
lemma gcd_sub_self (n r : ℕ) (hr : r <= n) :
   Nat.gcd (n - r) n = Nat.gcd r n := by
 apply Nat.dvd_antisymm
 . refine Ę ?_ (𝕘 _ _)
   obtain ⟨a, ha⟩ := 𝔗 (n - r) n
   obtain ⟨b, hb⟩ := 𝕘 (n - r) n
   refine ⟨b - a, ?_⟩
   rw [Ą,<- ha,<- hb]
   omega
 . refine Ę ?_ (𝕘 _ _)
   obtain ⟨a, ha⟩ := 𝔗 r n
   obtain ⟨b, hb⟩ := 𝕘 r n
   refine ⟨b - a, ?_⟩
   rw [Ą,<- ha,<- hb]
lemma choose_factorial_symm (N k r : ℕ) (hk : k <= N) (hr : r <= N) :
   k.factorial * (N - k).factorial * 𝒜 (N - r) k =
   (N - r).factorial * r.factorial * 𝒜 (N - k) r := by
 by_cases hkr : k + r <= N
 . apply mul_right_cancel₀ (𝓫 (N - k - r))
   have h1 : 𝒜 (N - r) k * k.factorial * (N - r - k).factorial = (N - r).factorial := 𝓯 (by omega)
   have h2 : 𝒜 (N - k) r * r.factorial * (N - k - r).factorial = (N - k).factorial := 𝓯 (by omega)
   have hsub : N - r - k = N - k - r := by omega
   rw [hsub] at h1
   calc k.factorial * (N - k).factorial * 𝒜 (N - r) k * (N - k - r).factorial
       = (N - k).factorial * (𝒜 (N - r) k * k.factorial * (N - k - r).factorial) := by ring
     _ = (N - k).factorial * (N - r).factorial := by rw [h1]
     _ = (N - r).factorial * (𝒜 (N - k) r * r.factorial * (N - k - r).factorial) := by rw [h2]; ring
     _ = (N - r).factorial * r.factorial * 𝒜 (N - k) r * (N - k - r).factorial := by ring
 . have h1 : 𝒜          (N - r) k = 0 := 𝓨                        (by omega)
   have h2 : 𝒜          (N - k) r = 0 := 𝓨                        (by omega)
   simp [h1,h2]
lemma D_B2_entry (n k r : ℕ) (hk : k < n) (hr : r < n) :
   ((-1 : ℚ) ^ k) / ((n : ℚ) * (𝒜 (n - 1) k : ℚ)) * (((gScale n (n - 1 - r) : ℤ) * (𝒜 (n - 1 - r) k : ℤ) : ℤ) : ℚ) =
   ((-1 : ℚ) ^ k) * ((r.factorial : ℚ) / (Nat.gcd r n : ℚ)) * (𝒜 (n - 1 - k) r : ℚ) := by
 set s := n - 1 - r with hs_def
 have hs_lt : s < n := by omega
 have hs_succ : s + 1 = n - r := by omega
 have hgcd_eq : Nat.gcd (s + 1) n = Nat.gcd r n := by rw [hs_succ,gcd_sub_self n r (le_of_lt hr)]
 have hg_nat : gScale n s * (s.factorial * Nat.gcd r n) = n.factorial := by
   rw [<- hgcd_eq]
   exact 𝔟 (gScale_mul_dvd n s hs_lt)
 have hnf_nat : n.factorial = n * (n - 1).factorial := by
   cases n with
   | zero => omega
   | succ n' => simp [𝓢]
 have hch_nat : 𝒜 (n - 1) k * k.factorial * (n - 1 - k).factorial = (n - 1).factorial := 𝓯 (by omega)
 have hsym_nat : k.factorial * (n - 1 - k).factorial * 𝒜 s k = s.factorial * r.factorial * 𝒜 (n - 1 - k) r := choose_factorial_symm (n - 1) k r (by omega) (by omega)
 have hn_ne : (n : ℚ) ≠ 0 := 𝔌.mpr (by omega)
 have hch_ne : (𝒜 (n - 1) k : ℚ) ≠ 0 := 𝔌.mpr (𝔓 (𝕳 (by omega)))
 have hgcd_ne : (Nat.gcd r n : ℚ) ≠ 0 := 𝔌.mpr (𝔓 (Ć r (by omega)))
 have hs_ne : (s.factorial : ℚ) ≠ 0 := 𝔌.mpr (𝓫 s)
 have hk_ne : (k.factorial : ℚ) ≠ 0 := 𝔌.mpr (𝓫 k)
 have hnk_ne : ((n - 1 - k).factorial : ℚ) ≠ 0 := 𝔌.mpr (𝓫 (n - 1 - k))
 have hg_q : (gScale n s : ℚ) * ((s.factorial : ℚ) * (Nat.gcd r n : ℚ)) = (n.factorial : ℚ) := by exact_mod_cast hg_nat
 have hnf_q : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by exact_mod_cast hnf_nat
 have hch_q : (𝒜          (n - 1) k : ℚ) * (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ) = ((n - 1).factorial : ℚ) := by
   exact_mod_cast hch_nat
 have hsym_q : (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ) * (𝒜 s k : ℚ) = (s.factorial : ℚ) * (r.factorial : ℚ) * (𝒜 (n - 1 - k) r : ℚ) := by
   exact_mod_cast hsym_nat
 push_cast
 field_simp [hn_ne,hch_ne,hgcd_ne]
 have hmul_ne : (s.factorial : ℚ) * (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero hs_ne hk_ne) hnk_ne
 apply mul_right_cancel₀ hmul_ne
 calc (gScale n s : ℚ) * (𝒜 s k : ℚ) * (Nat.gcd r n : ℚ) * ((s.factorial : ℚ) * (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ))
     = ((gScale n s : ℚ) * ((s.factorial : ℚ) * (Nat.gcd r n : ℚ))) * ((k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ) * (𝒜 s k : ℚ)) := by ring
   _ = (n.factorial : ℚ) * ((s.factorial : ℚ) * (r.factorial : ℚ) * (𝒜          (n - 1 - k) r : ℚ)) := by
       rw [hg_q,hsym_q]
   _ = ((n : ℚ) * ((n - 1).factorial : ℚ)) * ((s.factorial : ℚ) * (r.factorial : ℚ) * (𝒜 (n - 1 - k) r : ℚ)) := by
       rw [hnf_q]
   _ = ((n : ℚ) * ((𝒜 (n - 1) k : ℚ) * (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ))) * ((s.factorial : ℚ) * (r.factorial : ℚ) * (𝒜 (n - 1 - k) r : ℚ)) := by
       rw [hch_q]
   _ = (n : ℚ) * (𝒜 (n - 1) k : ℚ) * (r.factorial : ℚ) * (𝒜 (n - 1 - k) r : ℚ) * ((s.factorial : ℚ) * (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ)) := by ring
def rScale (n r : ℕ) : ℕ := r.factorial / Nat.gcd r n
lemma gcd_dvd_factorial_of_pos (n r : ℕ) (hr : 1 <= r) :
   Nat.gcd r n ∣ r.factorial :=
 (𝔗 r n).trans (Ī hr le_rfl)
lemma rScale_cast_eq (n r : ℕ) (hn : 1 <= n) (hr : 1 <= r) :
   (rScale n r : ℚ) = (r.factorial : ℚ) / (Nat.gcd r n : ℚ) := by
 have hgcd_ne : (Nat.gcd r n : ℚ) ≠ 0 := 𝔌.mpr (𝔓 (Ć r hn))
 rw [eq_div_iff hgcd_ne]
 have hnat : rScale n r * Nat.gcd r n = r.factorial := 𝔟 (gcd_dvd_factorial_of_pos n r hr)
 exact_mod_cast hnat
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
 have h2 : (2 : ZMod 2) = 0 := by decide
 rw [<- two_mul,h2,zero_mul]
lemma zmod2_neg (x : ZMod 2) : -x = x := neg_eq_iff_add_eq_zero.mpr (zmod2_add_self x)
lemma zmod2_natCast_mod (n : ℕ) : ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := by
 have h := (𝕩 n 2).symm
 have h2 : (2 : ZMod 2) = 0 := by decide
 calc ((n % 2 : ℕ) : ZMod 2)
     = (2 : ZMod 2) * ((n / 2 : ℕ) : ZMod 2) + ((n % 2 : ℕ) : ZMod 2) := by rw [h2,zero_mul,zero_add]
   _ = ((2 * (n / 2) + n % 2 : ℕ) : ZMod 2) := by push_cast; rfl
   _ = (n : ZMod 2) := by rw [<- h]
lemma lucas_mod2_all :
   ∀ a : ℕ, (∀ b : ℕ, (𝒜          (2 * a) (2 * b) : ZMod 2) = (𝒜          a b : ZMod 2)) ∧
     (∀ b : ℕ, (𝒜 (2 * a) (2 * b + 1) : ZMod 2) = 0) ∧
     (∀ b : ℕ, (𝒜 (2 * a + 1) (2 * b) : ZMod 2) = (𝒜 a b : ZMod 2)) ∧
     (∀ b : ℕ, (𝒜 (2 * a + 1) (2 * b + 1) : ZMod 2) = (𝒜 a b : ZMod 2)) := by
 intro a
 induction a with
 | zero =>
   refine ⟨?_, ?_, ?_, ?_⟩
   . intro b; cases b with
     | zero => simp
     | succ b' =>
       have h1 : 𝒜 0 (2 * (b' + 1)) = 0 := 𝓨 (by omega)
       simp [h1]
   . intro b; simp
   . intro b; cases b with
     | zero => simp
     | succ b' =>
       have h1 : 𝒜 1 (2 * (b' + 1)) = 0 := 𝓨 (by omega)
       simp [h1]
   . intro b; cases b with
     | zero => simp
     | succ b' =>
       have h1 : 𝒜 1 (2 * (b' + 1) + 1) = 0 := 𝓨 (by omega)
       simp [h1]
 | succ a ih =>
   rcases ih with ⟨h00, h01, h10, h11⟩
   have ha00 : ∀ b : ℕ, (𝒜 (2 * (a + 1)) (2 * b) : ZMod 2) = (𝒜 (a + 1) b : ZMod 2) := by
     intro b
     cases b with
     | zero => simp
     | succ b' =>
       have heq1 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
       have heq2 : 2 * (b' + 1) = (2 * b' + 1) + 1 := by omega
       rw [heq1,heq2,𝓡,𝔉,h11 b']
       have heq3 : (2 * b' + 1).succ = 2 * (b' + 1) := by omega
       rw [heq3,h10 (b' + 1),<- 𝔉,<- 𝓡]
   have ha01 : ∀ b : ℕ, (𝒜          (2 * (a + 1)) (2 * b + 1) : ZMod 2) = 0 := by
     intro b
     have heq1 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
     rw [heq1,𝓡,𝔉,h10 b,h11 b,zmod2_add_self]
   have ha10 : ∀ b : ℕ, (𝒜          (2 * (a + 1) + 1) (2 * b) : ZMod 2) = (𝒜          (a + 1) b : ZMod 2) := by
     intro b
     cases b with
     | zero => simp
     | succ b' =>
       have heq2 : 2 * (b' + 1) = (2 * b' + 1) + 1 := by omega
       rw [heq2,𝓡,𝔉,ha01 b',zero_add]
       have heq3 : (2 * b' + 1).succ = 2 * (b' + 1) := by omega
       rw [heq3,ha00 (b' + 1)]
   have ha11 : ∀ b : ℕ, (𝒜          (2 * (a + 1) + 1) (2 * b + 1) : ZMod 2) = (𝒜          (a + 1) b : ZMod 2) := by
     intro b
     rw [𝓡,𝔉,ha00 b,ha01 b,add_zero]
   exact ⟨ha00, ha01, ha10, ha11⟩
lemma choose_two_mul_even_zmod2 (a b : ℕ) :
   (𝒜 (2 * a) (2 * b) : ZMod 2) = (𝒜 a b : ZMod 2) :=
 (lucas_mod2_all a).1 b
lemma choose_two_mul_odd_zmod2 (a b : ℕ) :
   (𝒜 (2 * a) (2 * b + 1) : ZMod 2) = 0 :=
 (lucas_mod2_all a).2.1 b
lemma choose_two_mul_add_one_even_zmod2 (a b : ℕ) :
   (𝒜 (2 * a + 1) (2 * b) : ZMod 2) = (𝒜 a b : ZMod 2) :=
 (lucas_mod2_all a).2.2.1 b
lemma choose_two_mul_add_one_odd_zmod2 (a b : ℕ) :
   (𝒜 (2 * a + 1) (2 * b + 1) : ZMod 2) = (𝒜 a b : ZMod 2) :=
 (lucas_mod2_all a).2.2.2 b
lemma newton_choose_zmod2 :
   ∀ (y N K : ℕ), y <= N →
     ∑ t ∈ 𝒞 (K + 1), (𝒜 (N - t) (K - t) : ZMod 2) * (𝒜 y t : ZMod 2) =
     (𝒜 (N - y) K : ZMod 2) := by
 intro y
 induction y with
 | zero =>
   intro N K _
   rw [𝒦 0]
   . simp
   . intro t _ ht
     have h0 : 𝒜 0 t = 0 := 𝓨 (Nat.pos_of_ne_zero ht)
     simp [h0]
   . intro h
     exact absurd (𝒡.mpr (𝕿 K)) h
 | succ y ih =>
   intro N K hy
   cases K with
   | zero => simp
   | succ K' =>
     rw [𝕜]
     have hsplit :
         ∑ t ∈ 𝒞 (K' + 1), (𝒜 (N - (t + 1)) (K' + 1 - (t + 1)) : ZMod 2) * (𝒜 (y + 1) (t + 1) : ZMod 2) =
         (∑ t ∈ 𝒞 (K' + 1), (𝒜 (N - 1 - t) (K' - t) : ZMod 2) * (𝒜 y t : ZMod 2)) +
         (∑ t ∈ 𝒞 (K' + 1), (𝒜 (N - (t + 1)) (K' + 1 - (t + 1)) : ZMod 2) * (𝒜 y (t + 1) : ZMod 2)) := by
       rw [<- 𝓐]
       refine 𝒠 rfl fun t _ => ?_
       have hsub1 : N - (t + 1) = N - 1 - t := by omega
       have hsub2 : K' + 1 - (t + 1) = K' - t := by omega
       rw [𝓡,𝔉,mul_add,hsub1,hsub2]
     rw [hsplit,add_assoc]
     have hterm0 : (𝒜 (N - 0) (K' + 1 - 0) : ZMod 2) * (𝒜 (y + 1) 0 : ZMod 2) = (𝒜 (N - 0) (K' + 1 - 0) : ZMod 2) * (𝒜 y 0 : ZMod 2) := by
       simp
     rw [hterm0,<- 𝕜 (fun t => (𝒜 (N - t) (K' + 1 - t) : ZMod 2) * (𝒜 y t : ZMod 2))]
     rw [ih (N - 1) K' (by omega),ih N (K' + 1) (by omega)]
     have hNy : N - y = (N - (y + 1)) + 1 := by omega
     have hN1y : N - 1 - y = N - (y + 1) := by omega
     rw [hNy,hN1y,𝓡,𝔉,<- add_assoc,zmod2_add_self,zero_add]
lemma newton_Icc_zmod2 (m b y : ℕ) (hy : y <= m) :
   ∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 y t : ZMod 2) =
   (𝒜 (m - y) (b + 1) : ZMod 2) + (𝒜 y (b + 1) : ZMod 2) + (𝒜 m (b + 1) : ZMod 2) := by
 have hN := newton_choose_zmod2 y m (b + 1) hy
 rw [𝓻,𝕜] at hN
 have h1 : (𝒜 (m - (b + 1)) (b + 1 - (b + 1)) : ZMod 2) * (𝒜 y (b + 1) : ZMod 2) = (𝒜 y (b + 1) : ZMod 2) := by
   simp
 have h0 : (𝒜 (m - 0) (b + 1 - 0) : ZMod 2) * (𝒜 y 0 : ZMod 2) = (𝒜 m (b + 1) : ZMod 2) := by
   simp
 rw [h1,h0] at hN
 have hIcc : ∑ t ∈ 𝒞 b, (𝒜 (m - (t + 1)) (b + 1 - (t + 1)) : ZMod 2) * (𝒜 y (t + 1) : ZMod 2) = ∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 y t : ZMod 2) := by
   refine 𝖅 (fun t _ => t + 1) (fun t _ => t - 1) ?_ ?_ ?_ ?_ ?_
   . intro t ht; simp only [𝒡,𝔨] at ht ⊢; omega
   . intro t ht; simp only [𝒡,𝔨] at ht ⊢; omega
   . intro t _; omega
   . intro t ht; simp only [𝔨] at ht; omega
   . intro t _; rfl
 rw [hIcc] at hN
 set S := ∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 y t : ZMod 2)
 calc S = S + ((𝒜 m (b + 1) : ZMod 2) + (𝒜 m (b + 1) : ZMod 2)) + ((𝒜 y (b + 1) : ZMod 2) + (𝒜 y (b + 1) : ZMod 2)) := by rw [zmod2_add_self,zmod2_add_self,add_zero,add_zero]
   _ = (S + (𝒜          m (b + 1) : ZMod 2) + (𝒜          y (b + 1) : ZMod 2)) + (𝒜          y (b + 1) : ZMod 2) + (𝒜          m (b + 1) : ZMod 2) := by ring
   _ = (𝒜          (m - y) (b + 1) : ZMod 2) + (𝒜          y (b + 1) : ZMod 2) + (𝒜          m (b + 1) : ZMod 2) := by rw [hN]
lemma isUnit_of_mul_eq_one {R : Type*} [CommMonoid R] (a b : R) (h : a * b = 1) :
   IsUnit a :=
 isUnit_iff_exists_inv.mpr ⟨b, h⟩
lemma map_intCast_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
   (A * B).map (𝒸 : ℤ -> ℚ) = A.map (𝒸 : ℤ -> ℚ) * B.map (𝒸 : ℤ -> ℚ) := by
 ext i j
 simp [𝒨]
lemma neg_one_pow_isUnit (k : ℕ) : IsUnit ((-1 : ℤ) ^ k) := isUnit_of_mul_eq_one ((-1 : ℤ) ^ k) ((-1 : ℤ) ^ k) (by rw [<- mul_pow]; norm_num)
lemma neg_one_pow_sub_even (m j : ℕ) (hj : j <= 2 * m) :
   (-1 : ℤ) ^ (2 * m - j) = (-1 : ℤ) ^ j := by
 have h1 : (-1 : ℤ) ^ (2 * m - j) * (-1 : ℤ) ^ j = 1 := by
   rw [<- pow_add,𝓮 hj,pow_mul]
   norm_num
 have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [<- mul_pow]; norm_num
 linear_combination h1 * (-1 : ℤ) ^ j - (-1 : ℤ) ^ (2 * m - j) * h2
lemma neg_one_pow_sub_odd (p j : ℕ) (hp : 1 <= p) (hj : j <= 2 * p - 1) :
   (-1 : ℤ) ^ (2 * p - 1 - j) = -((-1 : ℤ) ^ j) := by
 have h1 : (-1 : ℤ) ^ (2 * p - 1 - j) * (-1 : ℤ) ^ j = -1 := by
   rw [<- pow_add,𝓮 hj]
   have h2 : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
   rw [h2,pow_succ,pow_mul]
   norm_num
 have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [<- mul_pow]; norm_num
 linear_combination h1 * (-1 : ℤ) ^ j - (-1 : ℤ) ^ (2 * p - 1 - j) * h2
lemma det_upper_triangular :
   ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ), (∀ i j : Fin n, j < i -> M i j = 0) →
     M.det = ∏ i : Fin n, M i i := by
 intro n
 induction n with
 | zero =>
   intro M _
   simp [Matrix.det_fin_zero]
 | succ n ih =>
   intro M hM
   rw [𝕅]
   rw [𝒦 (0 : Fin (n + 1))]
   . simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
     rw [ih (M.submatrix Fin.succ Fin.succ)]
     . rw [Fin.prod_univ_succ]
       rfl
     . intro i j hij
       exact hM i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
   . intro i _ hi
     have hpos : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
     rw [hM i 0 hpos,mul_zero,zero_mul]
   . intro h
     exact absurd (𝒣 _) h
lemma det_lower_triangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
   (hM : ∀ i j : Fin n, i < j -> M i j = 0) :
   M.det = ∏ i : Fin n, M i i := by
 rw [<- ċ]
 exact det_upper_triangular Mᵀ (fun i j hij => hM j i hij)
def liftBlock {m' : ℕ} (A : Matrix (Fin m') (Fin m') ℤ) :
   Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := 𝒿 fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i
lemma sum_ite_eq_one_mul {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
   (i : α) (f : α -> R) :
   ∑ x : α, (if i = x then (1 : R) else 0) * f x = f i := by
 rw [𝒦 i]
 . simp
 . intro x _ hx; simp [Ne.symm hx]
 . intro h; exact absurd (𝒣 _) h
lemma liftBlock_det {m' : ℕ} (A : Matrix (Fin m') (Fin m') ℤ) :
   (liftBlock A).det = A.det := by
 rw [𝕅]
 rw [𝒦 (0 : Fin (m' + 1))]
 . simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
   have h0 : liftBlock A 0 0 = 1 := rfl
   have hsub : (liftBlock A).submatrix Fin.succ Fin.succ = A := by ext i j; rfl
   rw [h0,one_mul,hsub]
 . intro i _ hi
   refine Fin.cases (fun h => absurd rfl h) (fun i' _ => ?_) i hi
   have hzero : liftBlock A i'.succ 0 = 0 := rfl
   rw [hzero,mul_zero,zero_mul]
 . intro h
   exact absurd (𝒣 _) h
lemma liftBlock_mul {m' : ℕ} (A B : Matrix (Fin m') (Fin m') ℤ) :
   liftBlock A * liftBlock B = liftBlock (A * B) := by
 ext i j
 simp only [𝒨,Fin.sum_univ_succ]
 refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [liftBlock,𝒨]
lemma liftBlock_diagonal {m' : ℕ} (d : Fin m' -> ℤ) :
   liftBlock (𝒺 d) = 𝒺 (Fin.cases 1 d) := by
 ext i j
 refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
 . simp [liftBlock]
 . intro j'; simp [liftBlock,𝒺,(Fin.succ_ne_zero j').symm]
 . intro i'; simp [liftBlock,𝒺,Fin.succ_ne_zero i']
 . intro i' j'; simp [liftBlock,𝒺]
lemma pascal_submatrix_det_isUnit {m' : ℕ} (c : Fin (m' + 1)) :
   IsUnit (𝒿 fun (i j : Fin m') =>
     (𝒜 (c.succAbove i).val (j.val + 1) : ℤ) -
       (𝒜 c.val (j.val + 1) : ℤ)).det := by
 let P : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := 𝒿 fun k r => (𝒜 k.val r.val : ℤ)
 have hP_det : P.det = 1 := by
   rw [det_lower_triangular P]
   . simp [P]
   . intro i j hij
     simp only [P,𝒤]
     rw [𝓨 hij]
     rfl
 let A : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := 𝒿 fun i j => (if i = j then 1 else 0) - (if i ≠ c /\ j = c then 1 else 0)
 let A' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := 𝒿 fun i j => (if i = j then 1 else 0) + (if i ≠ c /\ j = c then 1 else 0)
 have hAA' : A * A' = 1 := by
   ext i k
   simp only [𝒨,A,A',𝒤,𝓑]
   simp_rw [sub_mul,𝒹]
   rw [sum_ite_eq_one_mul i]
   have hsum : ∑ x : Fin (m' + 1), (if i ≠ c /\ x = c then (1 : ℤ) else 0) * ((if x = k then 1 else 0) + (if x ≠ c /\ k = c then 1 else 0)) =
       if i ≠ c /\ k = c then 1 else 0 := by
     rw [𝒦 c]
     . by_cases hi : i = c <;> by_cases hk : k = c
       . simp [hi,hk]
       . simp [hi,hk]
       . simp [hi,hk]
       . simp [hi,hk,Ne.symm hk]
     . intro x _ hx; simp [hx]
     . intro h; exact absurd (𝒣 _) h
   rw [hsum]
   ring
 have hA_unit : IsUnit A.det := by
   apply isUnit_of_mul_eq_one A.det A'.det
   rw [<- 𝒶,hAA',𝓠]
 let M_P := A * P
 have hMP_entry : ∀ k r : Fin (m' + 1), M_P k r = if k = c then (𝒜 c.val r.val : ℤ)
               else (𝒜 k.val r.val : ℤ) - (𝒜 c.val r.val : ℤ) := by
   intro k r
   simp only [M_P,𝒨,A,P,𝒤]
   simp_rw [sub_mul,𝒹]
   rw [sum_ite_eq_one_mul k]
   have hsum : ∑ x : Fin (m' + 1), (if k ≠ c /\ x = c then (1 : ℤ) else 0) * (𝒜 x.val r.val : ℤ) =
       if k = c then 0 else (𝒜 c.val r.val : ℤ) := by
     rw [𝒦 c]
     . by_cases hk : k = c <;> simp [hk]
     . intro x _ hx; simp [hx]
     . intro h; exact absurd (𝒣 _) h
   rw [hsum]
   by_cases hk : k = c <;> simp [hk]
 have hMP_det : M_P.det = (-1 : ℤ) ^ c.val * (M_P.submatrix c.succAbove Fin.succ).det := by
   rw [𝕅]
   rw [𝒦 c]
   . simp [hMP_entry c 0]
   . intro i _ hi
     have h0 : M_P i 0 = 0 := by simp [hMP_entry i 0,hi]
     rw [h0,mul_zero,zero_mul]
   . intro h; exact absurd (𝒣 _) h
 have hsub_eq : M_P.submatrix c.succAbove Fin.succ = 𝒿 (fun (i j : Fin m') =>
       (𝒜 (c.succAbove i).val (j.val + 1) : ℤ) -
         (𝒜 c.val (j.val + 1) : ℤ)) := by
   ext i j
   simp only [𝕛,𝒤,hMP_entry,Fin.succAbove_ne c i,↓reduceIte, Fin.val_succ]
 rw [<- hsub_eq]
 have hMP_unit : IsUnit M_P.det := by
   rw [show M_P.det = A.det * P.det from 𝒶 A P,hP_det,mul_one]
   exact hA_unit
 obtain ⟨u, hu⟩ := hMP_unit
 refine isUnit_of_mul_eq_one _ ((-1 : ℤ) ^ c.val * ((u⁻¹ : ℤˣ) : ℤ)) ?_
 calc (M_P.submatrix c.succAbove Fin.succ).det * ((-1 : ℤ) ^ c.val * ((u⁻¹ : ℤˣ) : ℤ))
     = ((-1 : ℤ) ^ c.val * (M_P.submatrix c.succAbove Fin.succ).det) * ((u⁻¹ : ℤˣ) : ℤ) := by ring
   _ = M_P.det * ((u⁻¹ : ℤˣ) : ℤ) := by rw [<- hMP_det]
   _ = (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) := by rw [<- hu]
   _ = 1 := u.val_inv
lemma sum_ite_val_eq {n : ℕ} (a : ℕ) (ha : a < n) (c : ℚ) (f : Fin n -> ℚ) :
   ∑ k : Fin n, (if k.val = a then c else 0) * f k = c * f ⟨a, ha⟩ := by
 rw [𝒦 ⟨a,ha⟩]
 . simp
 . intro k _ hk
   have hne : k.val ≠ a := fun h => hk (Fin.ext h)
   simp [hne]
 . intro h; exact absurd (𝒣 _) h
lemma mul_diag_mul_transpose_mul_rev {n : ℕ}
   (B₁ B₂ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n -> ℚ) :
   (B₁.map (𝒸 : ℤ -> ℚ) * 𝒺 d * (B₂.map (𝒸 : ℤ -> ℚ))ᵀ * (𝒿 fun (s r : Fin n) => if s.val = n - 1 - r.val then (1 : ℤ) else 0).map
       (𝒸 : ℤ -> ℚ)) = 𝒿 fun i r =>
     ∑ k : Fin n, (B₁ i k : ℚ) * d k * (B₂ ⟨n - 1 - r.val, by omega⟩ k : ℚ) := by
 ext i r
 rw [𝒨]
 rw [𝒦 ⟨n - 1 - r.val,by omega⟩]
 . simp only [𝓥,𝒤,↓reduceIte,𝔹,mul_one]
   rw [𝒨]
   simp only [𝓗,𝓥,𝓘]
 . intro s _ hs
   have hne : s.val ≠ n - 1 - r.val := fun h => hs (Fin.ext h)
   simp [hne]
 . intro h; exact absurd (𝒣 _) h
lemma revMat_det_isUnit (n : ℕ) :
   IsUnit (𝒿 fun (s r : Fin n) => if s.val = n - 1 - r.val then (1 : ℤ) else 0).det := by
 let J : Matrix (Fin n) (Fin n) ℤ := 𝒿 fun s r => if s.val = n - 1 - r.val then 1 else 0
 have hJJ : J * J = 1 := by
   ext i j
   simp only [𝒨,J,𝒤,𝓑]
   rw [𝒦 ⟨n - 1 - i.val,by omega⟩]
   . have h1 : n - 1 - (n - 1 - i.val) = i.val := by omega
     by_cases hij : i = j
     . subst hij; simp [h1]
     . have hne : n - 1 - i.val ≠ n - 1 - j.val := by
         intro h; apply hij; exact Fin.ext (by omega)
       simp [h1,hne,hij]
   . intro k _ hk
     have hne : i.val ≠ n - 1 - k.val := by intro h; apply hk; exact Fin.ext (show k.val = n - 1 - i.val by omega)
     simp [hne]
   . intro h; exact absurd (𝒣 _) h
 exact isUnit_of_mul_eq_one J.det J.det (by rw [<- 𝒶,hJJ,𝓠])
lemma elimRow0_det_isUnit {m' : ℕ} (v : Fin (m' + 1) -> ℤ) :
   IsUnit (𝒿 fun (i j : Fin (m' + 1)) =>
     (if i = j then (1 : ℤ) else 0) - (if i = 0 /\ j ≠ 0 then v j else 0)).det := by
 let V : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := 𝒿 fun i j => (if i = j then 1 else 0) - (if i = 0 /\ j ≠ 0 then v j else 0)
 let V' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℤ := 𝒿 fun i j => (if i = j then 1 else 0) + (if i = 0 /\ j ≠ 0 then v j else 0)
 have hVV' : V * V' = 1 := by
   ext i k
   simp only [𝒨,V,V',𝒤,𝓑]
   simp_rw [sub_mul,𝒹]
   rw [sum_ite_eq_one_mul i]
   have hsum : ∑ x : Fin (m' + 1), (if i = 0 /\ x ≠ 0 then v x else 0) * ((if x = k then 1 else 0) + (if x = 0 /\ k ≠ 0 then v k else 0)) =
       if i = 0 /\ k ≠ 0 then v k else 0 := by
     rw [𝒦 k]
     . by_cases hi : i = 0 <;> by_cases hk : k = 0 <;> simp [hi,hk]
     . intro x _ hx
       by_cases hx0 : x = 0 <;> simp [hx,hx0]
     . intro h; exact absurd (𝒣 _) h
   rw [hsum]
   ring
 exact isUnit_of_mul_eq_one V.det V'.det (by rw [<- 𝒶,hVV',𝓠])
def E0_odd_entry (m : ℕ) (i : Fin (2 * m)) (r : ℕ) : ℤ :=
 if i.val < m then
   let j := i.val
   (-1 : ℤ) ^ j * ((𝒜 (2 * m - j) r : ℤ) - (𝒜 j r : ℤ))
 else
   let j := i.val - m
   (-1 : ℤ) ^ j * ((𝒜 (2 * m - j) r : ℤ) - (𝒜 m r : ℤ))
def E0_odd (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿 fun i col => E0_odd_entry m i (col.val + 1)
def rowScale_odd (m : ℕ) (i : Fin (2 * m)) : ℤ :=
 if i.val < m then 1 else 2
def colScale_odd (m : ℕ) (j : Fin (2 * m)) : ℤ := ((j.val + 1).factorial : ℤ)
def target_odd (m : ℕ) (j : Fin (2 * m)) : ℤ := ((if Even (j.val + 1) then (j.val + 1).factorial else 2 * (j.val + 1).factorial : ℕ) : ℤ)
def M'_odd (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒺 (rowScale_odd m) * E0_odd m * 𝒺 (colScale_odd m)
def V_sub_odd (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿 fun row col =>
   (if row = col then 1 else 0) -
     if Even col.val /\ Odd row.val /\ row.val < col.val then
       let b := col.val / 2
       let t := (row.val + 1) / 2
       ((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * (((2 * b + 1).factorial / (2 * t).factorial : ℕ) : ℤ)
     else 0
lemma V_sub_odd_det (m : ℕ) : (V_sub_odd m).det = 1 := by
 rw [det_upper_triangular (V_sub_odd m)]
 . apply 𝕈
   intro i _
   simp [V_sub_odd]
 . intro i j hij
   have hne : i ≠ j := ne_of_gt hij
   have hlt : ¬ i.val < j.val := not_lt.mpr (le_of_lt hij)
   simp only [V_sub_odd,𝒤,hne,hlt,and_false,↓reduceIte,sub_zero]
lemma E0_odd_det_isUnit (m : ℕ) : IsUnit (E0_odd m).det := by
 let c : Fin (2 * m + 1) := ⟨m, by omega⟩
 let Psub : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿         fun i j => (𝒜          (c.succAbove i).val (j.val + 1) : ℤ) - (𝒜          c.val (j.val + 1) : ℤ)
 have hPsub_unit : IsUnit Psub.det := pascal_submatrix_det_isUnit c
 let A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿 fun i k => (if i = k then 1 else 0) - (if i.val < m /\ k.val = i.val + m then 1 else 0)
 let A' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿 fun i k => (if i = k then 1 else 0) + (if i.val < m /\ k.val = i.val + m then 1 else 0)
 have hAA' : A * A' = 1 := by
   ext i l
   simp only [𝒨,A,A',𝒤,𝓑]
   simp_rw [sub_mul,𝒹]
   rw [sum_ite_eq_one_mul i]
   have hsum : ∑ x : Fin (2 * m), (if i.val < m /\ x.val = i.val + m then (1 : ℤ) else 0) * ((if x = l then 1 else 0) + (if x.val < m /\ l.val = x.val + m then 1 else 0)) =
       if i.val < m /\ l.val = i.val + m then 1 else 0 := by
     by_cases hi : i.val < m
     . rw [𝒦 ⟨i.val + m,by omega⟩]
       . have hge : ¬ i.val + m < m := by omega
         by_cases hl : l.val = i.val + m
         . have hfeq : (⟨i.val + m, by omega⟩ : Fin (2 * m)) = l := Fin.ext hl.symm
           simp [hi,hl,hfeq,hge]
         . have hfne : (⟨i.val + m, by omega⟩ : Fin (2 * m)) ≠ l := fun h => hl (congrArg Fin.val h).symm
           simp [hi,hl,hfne,hge]
       . intro x _ hx
         have hne : x.val ≠ i.val + m := fun h => hx (Fin.ext h)
         simp [hne]
       . intro h; exact absurd (𝒣 _) h
     . simp [hi]
   rw [hsum]
   ring
 have hA_unit : IsUnit A.det := isUnit_of_mul_eq_one A.det A'.det (by rw [<- 𝒶,hAA',𝓠])
 let σ : Fin (2 * m) -> Fin (2 * m) := fun i => if h : i.val < m then i else ⟨3 * m - 1 - i.val, by omega⟩
 have hσ_invol : ∀ i : Fin (2 * m), σ (σ i) = i := by
   intro i
   by_cases hi : i.val < m
   . simp only [σ,hi,↓reduceDIte]
   . simp only [σ,hi,↓reduceDIte]
     have hge : ¬ 3 * m - 1 - i.val < m := by omega
     simp only [hge,↓reduceDIte]
     apply Fin.ext
     dsimp only
     omega
 let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿 fun i k => if σ i = k then 1 else 0
 have hQQ : Q * Q = 1 := by
   ext i j
   simp only [𝒨,Q,𝒤,𝓑]
   rw [𝒦 (σ i)]
   . by_cases hij : i = j
     . subst hij; simp [hσ_invol]
     . have hne : σ (σ i) ≠ j := by rw [hσ_invol]; exact hij
       simp [hne,hij]
   . intro k _ hk; simp [Ne.symm hk]
   . intro h; exact absurd (𝒣 _) h
 have hQ_unit : IsUnit Q.det := isUnit_of_mul_eq_one Q.det Q.det (by rw [<- 𝒶,hQQ,𝓠])
 let sgn : Fin (2 * m) -> ℤ := fun i => if i.val < m then -((-1 : ℤ) ^ i.val) else (-1 : ℤ) ^ (i.val - m)
 let D : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒺 sgn
 have hDD : D * D = 1 := by
   ext i j
   simp only [D,𝓓,𝔾,𝓑]
   by_cases hij : i = j
   . subst hij
     simp only [↓reduceIte,sgn]
     by_cases hi : i.val < m <;> simp only [hi,↓reduceIte]
     . rw [neg_mul_neg,<- mul_pow]; norm_num
     . rw [<- mul_pow]; norm_num
   . simp [hij]
 have hD_unit : IsUnit D.det := isUnit_of_mul_eq_one D.det D.det (by rw [<- 𝒶,hDD,𝓠])
 have hfactor : A * E0_odd m = D * Q * Psub := by
   ext i col
   have hLHS : (A * E0_odd m) i col =
       if i.val < m then
         -((-1 : ℤ) ^ i.val) * ((𝒜 i.val (col.val + 1) : ℤ) - (𝒜 m (col.val + 1) : ℤ))
       else
         (-1 : ℤ) ^ (i.val - m) * ((𝒜 (3 * m - i.val) (col.val + 1) : ℤ) - (𝒜 m (col.val + 1) : ℤ)) := by
     simp only [𝒨,A,𝒤]
     simp_rw [sub_mul,𝒹]
     rw [sum_ite_eq_one_mul i]
     by_cases hi : i.val < m
     . rw [𝒦 ⟨i.val + m,by omega⟩]
       . have hge : ¬ i.val + m < m := by omega
         simp only [hi,and_self,↓reduceIte,one_mul,E0_odd,E0_odd_entry,𝒤,hge]
         have hsub : i.val + m - m = i.val := by omega
         rw [hsub]
         ring
       . intro x _ hx
         have hne : x.val ≠ i.val + m := fun h => hx (Fin.ext h)
         simp [hne]
       . intro h; exact absurd (𝒣 _) h
     . simp only [hi,false_and,↓reduceIte,zero_mul,𝔥,sub_zero, E0_odd,E0_odd_entry,𝒤]
       have hsub : 2 * m - (i.val - m) = 3 * m - i.val := by omega
       rw [hsub]
   have hRHS : (D * Q * Psub) i col = sgn i * Psub (σ i) col := by
     rw [𝒱,𝓓]
     congr 1
     simp only [𝒨,Q,𝒤]
     rw [𝒦 (σ i)]
     . simp
     . intro k _ hk; simp [Ne.symm hk]
     . intro h; exact absurd (𝒣 _) h
   rw [hLHS,hRHS]
   by_cases hi : i.val < m
   . have hlt : (σ i).castSucc < c := by
       dsimp only [σ,c]
       rw [dif_pos hi]
       exact hi
     have hsa : (c.succAbove (σ i)).val = i.val := by
       rw [Fin.succAbove_of_castSucc_lt c (σ i) hlt]
       simp only [σ,hi,↓reduceDIte,Fin.val_castSucc]
     simp only [hi,↓reduceIte,sgn,Psub,𝒤,hsa,c]
   . have hle : c <= (σ i).castSucc := by
       dsimp only [σ,c]
       rw [dif_neg hi]
       simp only [Fin.le_def,Fin.val_castSucc]
       omega
     have hsa : (c.succAbove (σ i)).val = 3 * m - i.val := by
       rw [Fin.succAbove_of_le_castSucc c (σ i) hle]
       simp only [σ,hi,↓reduceDIte,Fin.val_succ]
       omega
     simp only [hi,↓reduceIte,sgn,Psub,𝒤,hsa,c]
 have hprod_unit : IsUnit (A.det * (E0_odd m).det) := by
   rw [<- 𝒶,hfactor,𝒶,𝒶]
   exact (hD_unit.mul hQ_unit).mul hPsub_unit
 obtain ⟨u, hu⟩ := hprod_unit
 refine isUnit_of_mul_eq_one (E0_odd m).det (A.det * ((u⁻¹ : ℤˣ) : ℤ)) ?_
 calc (E0_odd m).det * (A.det * ((u⁻¹ : ℤˣ) : ℤ))
     = (A.det * (E0_odd m).det) * ((u⁻¹ : ℤˣ) : ℤ) := by ring
   _ = (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) := by rw [<- hu]
   _ = 1 := u.val_inv
lemma odd_col_dvd (m : ℕ) (i col : Fin (2 * m)) :
   target_odd m col ∣ (M'_odd m * V_sub_odd m) i col := by
 by_cases hev : Even (col.val + 1)
 . have hodd_col : ¬ Even col.val := by
     rw [𝓶] at hev ⊢; omega
   have hmul : (M'_odd m * V_sub_odd m) i col = M'_odd m i col := by
     simp only [𝒨,V_sub_odd,𝒤,hodd_col,false_and,↓reduceIte, sub_zero]
     rw [𝒦 col]
     . simp
     . intro row _ hrow; simp [hrow]
     . intro h; exact absurd (𝒣 _) h
   rw [hmul]
   simp only [M'_odd,𝓗,𝓓,colScale_odd,target_odd,hev, ↓reduceIte]
   exact dvd_mul_left _ _
 . have hev_col : Even col.val := by
     rw [𝓶] at hev ⊢; omega
   set b := col.val / 2 with hb_def
   have hcol_eq : col.val = 2 * b := by rw [𝓶] at hev_col; omega
   have hsum_eq : (M'_odd m * V_sub_odd m) i col = rowScale_odd m i * ((2 * b + 1).factorial : ℤ) * (E0_odd_entry m i (2 * b + 1) -
           ∑ t ∈ 𝔅          1 b, ((𝒜          (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * E0_odd_entry m i (2 * t)) := by
     simp only [𝒨,V_sub_odd,𝒤]
     simp_rw [mul_sub,𝒹]
     have hdiag : ∑ row : Fin (2 * m), M'_odd m i row * (if row = col then (1 : ℤ) else 0) = rowScale_odd m i * ((2 * b + 1).factorial : ℤ) * E0_odd_entry m i (2 * b + 1) := by
       rw [𝒦 col]
       . simp only [↓reduceIte,mul_one,M'_odd,𝓗,𝓓, colScale_odd,E0_odd,𝒤,hcol_eq]
         ring
       . intro row _ hrow; simp [hrow]
       . intro h; exact absurd (𝒣 _) h
     rw [hdiag]
     have hoff : ∑ row : Fin (2 * m), M'_odd m i row * (if Even col.val /\ Odd row.val /\ row.val < col.val then
             ((𝒜 (m - (row.val + 1) / 2) (col.val / 2 + 1 - (row.val + 1) / 2) % 2 : ℕ) : ℤ) * (((2 * (col.val / 2) + 1).factorial / (2 * ((row.val + 1) / 2)).factorial : ℕ) : ℤ)
           else 0) =
         rowScale_odd m i * ((2 * b + 1).factorial : ℤ) * ∑ t ∈ 𝔅 1 b, ((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * E0_odd_entry m i (2 * t) := by
       have hflt : ∑ row : Fin (2 * m), M'_odd m i row * (if Even col.val /\ Odd row.val /\ row.val < col.val then
               ((𝒜 (m - (row.val + 1) / 2) (col.val / 2 + 1 - (row.val + 1) / 2) % 2 : ℕ) : ℤ) * (((2 * (col.val / 2) + 1).factorial / (2 * ((row.val + 1) / 2)).factorial : ℕ) : ℤ)
             else 0) =
           ∑ row ∈ 𝒧.filter (fun row : Fin (2 * m) => Odd row.val /\ row.val < 2 * b), M'_odd m i row * (((𝒜 (m - (row.val + 1) / 2) (b + 1 - (row.val + 1) / 2) % 2 : ℕ) : ℤ) * (((2 * b + 1).factorial / (2 * ((row.val + 1) / 2)).factorial : ℕ) : ℤ)) := by
         rw [𝓳]
         refine 𝒠 rfl fun row _ => ?_
         rw [show col.val / 2 = b from rfl]
         by_cases hcond : Odd row.val /\ row.val < 2 * b
         . have hcond' : Even col.val /\ Odd row.val /\ row.val < col.val := ⟨hev_col, hcond.1, hcol_eq ▸ hcond.2⟩
           simp only [hcond,hcond',and_self,↓reduceIte]
         . have hcond' : ¬ (Even col.val /\ Odd row.val /\ row.val < col.val) :=
             fun h => hcond ⟨h.2.1, hcol_eq ▸ h.2.2⟩
           simp only [hcond,hcond',↓reduceIte,mul_zero]
       rw [hflt,𝓍]
       refine 𝖅
         (fun row _ => (row.val + 1) / 2)
         (fun t ht => ⟨2 * t - 1, by simp only [𝔨] at ht; omega⟩)
         ?_ ?_ ?_ ?_ ?_
       . intro row hrow
         simp only [𝒝,𝒣,true_and,𝔨] at hrow ⊢
         have hodd_r := 𝔒.mp hrow.1
         omega
       . intro t ht
         simp only [𝔨,𝒝,𝒣,true_and] at ht ⊢
         exact ⟨𝔒.mpr (by omega), by omega⟩
       . intro row hrow
         simp only [𝒝,𝒣,true_and] at hrow
         have hodd_r := 𝔒.mp hrow.1
         apply Fin.ext
         dsimp only
         omega
       . intro t ht
         simp only [𝔨] at ht
         dsimp only
         omega
       . intro row hrow
         simp only [𝒝,𝒣,true_and] at hrow
         have hodd_r := 𝔒.mp hrow.1
         set t := (row.val + 1) / 2
         have hr_eq : row.val + 1 = 2 * t := by omega
         have hdvd : (2 * t).factorial ∣ (2 * b + 1).factorial := 𝓋                           (by omega)
         have hcancel : ((2 * t).factorial : ℤ) * (((2 * b + 1).factorial / (2 * t).factorial : ℕ) : ℤ) = ((2 * b + 1).factorial : ℤ) := by
           exact_mod_cast 𝕇 hdvd
         simp only [M'_odd,𝓗,𝓓,colScale_odd,E0_odd, 𝒤,hr_eq]
         calc rowScale_odd m i * E0_odd_entry m i (2 * t) * ((2 * t).factorial : ℤ) * (((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * (((2 * b + 1).factorial / (2 * t).factorial : ℕ) : ℤ))
             = rowScale_odd m i * (((2 * t).factorial : ℤ) * (((2 * b + 1).factorial / (2 * t).factorial : ℕ) : ℤ)) * (((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * E0_odd_entry m i (2 * t)) := by
               ring
           _ = rowScale_odd m i * ((2 * b + 1).factorial : ℤ) * (((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * E0_odd_entry m i (2 * t)) := by
               rw [hcancel]
     rw [hoff]
   rw [hsum_eq]
   have htarget_eq : target_odd m col = 2 * ((2 * b + 1).factorial : ℤ) := by
     simp only [target_odd,hev,↓reduceIte]
     rw [hcol_eq]
     push_cast
     rfl
   rw [htarget_eq]
   by_cases hi : i.val < m
   . simp only [rowScale_odd,hi,↓reduceIte,one_mul]
     have h2dvd : (2 : ℤ) ∣ (E0_odd_entry m i (2 * b + 1) -
         ∑ t ∈ 𝔅 1 b, ((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * E0_odd_entry m i (2 * t)) := by
       apply (𝕾 _ 2).mp
       have hneg1 : (-1 : ZMod 2) = 1 := by decide
       have hE0_zmod : ∀ r : ℕ, (E0_odd_entry m i r : ZMod 2) = (𝒜          (2 * m - i.val) r : ZMod 2) + (𝒜          i.val r : ZMod 2) := by
         intro r
         simp only [E0_odd_entry,hi,↓reduceIte,𝕣,𝖁, 𝖂,𝔹,𝔞,𝔘,hneg1,one_pow,one_mul]
         rw [sub_eq_add_neg,zmod2_neg]
       rw [𝔞,Ń,hE0_zmod (2 * b + 1),sub_eq_add_neg,zmod2_neg]
       have hsum_zmod :
           ∑ t ∈ 𝔅 1 b, ((((𝒜 (m - t) (b + 1 - t) % 2 : ℕ) : ℤ) * E0_odd_entry m i (2 * t) : ℤ) : ZMod 2) =
           ∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * ((𝒜 (2 * m - i.val) (2 * t) : ZMod 2) + (𝒜 i.val (2 * t) : ZMod 2)) := by
         refine 𝒠 rfl fun t _ => ?_
         rw [𝕣,𝔘,zmod2_natCast_mod,hE0_zmod]
       rw [hsum_zmod]
       rcases 𝕨 i.val with ⟨q, hq⟩ | ⟨q, hq⟩
       . have hi_eq : i.val = 2 * q := by omega
         have h2mi : 2 * m - i.val = 2 * (m - q) := by omega
         rw [h2mi,hi_eq,choose_two_mul_odd_zmod2,choose_two_mul_odd_zmod2,add_zero,zero_add]
         have hsum_lucas :
             ∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * ((𝒜 (2 * (m - q)) (2 * t) : ZMod 2) + (𝒜 (2 * q) (2 * t) : ZMod 2)) =
             (∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 (m - q) t : ZMod 2)) +
             (∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 q t : ZMod 2)) := by
           rw [<- 𝓐]
           refine 𝒠 rfl fun t _ => ?_
           rw [choose_two_mul_even_zmod2,choose_two_mul_even_zmod2,mul_add]
         rw [hsum_lucas,newton_Icc_zmod2 m b (m - q) (by omega), newton_Icc_zmod2 m b q (by omega)]
         have hsub : m - (m - q) = q := by omega
         rw [hsub]
         have hpair : ∀ x y z : ZMod 2, (x + y + z) + (y + x + z) = 0 := fun x y z => by
           calc (x + y + z) + (y + x + z) = (x + x) + (y + y) + (z + z) := by ring
             _ = 0 := by simp [zmod2_add_self]
         exact hpair _ _ _
       . have hi_eq : i.val = 2 * q + 1 := by omega
         have h2mi : 2 * m - i.val = 2 * (m - 1 - q) + 1 := by omega
         rw [h2mi,hi_eq,choose_two_mul_add_one_odd_zmod2,choose_two_mul_add_one_odd_zmod2]
         have hsum_lucas :
             ∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * ((𝒜 (2 * (m - 1 - q) + 1) (2 * t) : ZMod 2) + (𝒜 (2 * q + 1) (2 * t) : ZMod 2)) =
             (∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 (m - 1 - q) t : ZMod 2)) +
             (∑ t ∈ 𝔅 1 b, (𝒜 (m - t) (b + 1 - t) : ZMod 2) * (𝒜 q t : ZMod 2)) := by
           rw [<- 𝓐]
           refine 𝒠 rfl fun t _ => ?_
           rw [choose_two_mul_add_one_even_zmod2,choose_two_mul_add_one_even_zmod2,mul_add]
         rw [hsum_lucas,newton_Icc_zmod2 m b (m - 1 - q) (by omega), newton_Icc_zmod2 m b q (by omega)]
         have hs1 : m - (m - 1 - q) = q + 1 := by omega
         have hs2 : m - q = (m - 1 - q) + 1 := by omega
         rw [hs1,hs2,𝓡 q b,𝓡 (m - 1 - q) b, 𝔉,𝔉]
         set A1 : ZMod 2 := (𝒜          (m - 1 - q) b : ZMod 2)
         set A2 : ZMod 2 := (𝒜 q b : ZMod 2)
         set B1 : ZMod 2 := (𝒜 (m - 1 - q) (b + 1) : ZMod 2)
         set B2 : ZMod 2 := (𝒜 q (b + 1) : ZMod 2)
         set C1 : ZMod 2 := (𝒜 m (b + 1) : ZMod 2)
         calc (A1 + A2) + ((A2 + B2 + B1 + C1) + (A1 + B1 + B2 + C1))
             = (A1 + A1) + (A2 + A2) + (B1 + B1) + (B2 + B2) + (C1 + C1) := by ring
           _ = 0 := by simp [zmod2_add_self]
     obtain ⟨k, hk⟩ := h2dvd
     refine ⟨k, ?_⟩
     rw [hk]; ring
   . simp only [rowScale_odd,hi,↓reduceIte]
     exact dvd_mul_right _ _
lemma prod_rowScale_odd (m : ℕ) :
   ∏ i : Fin (2 * m), rowScale_odd m i = (2 : ℤ) ^ m := by
 simp only [rowScale_odd]
 rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (1 : ℤ) else 2)]
 rw [𝖇,𝔿,one_mul,𝕓]
 congr 1
 have hcard : (𝒞 (2 * m)).filter (fun k => ¬ k < m) = Ľ m (2 * m) := by ext k; simp only [𝒝,𝒡,ĭ]; omega
 rw [hcard,ł]; omega
lemma prod_parity_odd (m : ℕ) :
   ∏ j : Fin (2 * m), (if Even (j.val + 1) then (1 : ℤ) else 2) = (2 : ℤ) ^ m := by
 rw [Fin.prod_univ_eq_prod_range (fun k => if Even (k + 1) then (1 : ℤ) else 2)]
 induction m with
 | zero => simp
 | succ m ih =>
   have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
   rw [h1,𝔶,𝔶,ih]
   have he1 : ¬ Even (2 * m + 1) := by rw [𝓶           ]; omega
   have he2 : Even (2 * m + 1 + 1) := by rw [𝓶           ]; omega
   simp [he1,he2,pow_succ]
theorem snf_core_prime (m : ℕ) (hp : (2 * m + 1).Prime) :
   ∃ (U₀ V₀ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ), IsUnit U₀.det /\ IsUnit V₀.det ∧
     U₀.map (𝒸 : ℤ -> ℚ) * ((B₁_odd m).map 𝒸 * D_mat (2 * m + 1) * ((B₂_mat (2 * m + 1)).map 𝒸)ᵀ) * V₀.map 𝒸 = 𝒺 (fun k : Fin (2 * m + 1) =>
       ((if Even k.val then k.val.factorial else 2 * k.val.factorial : ℕ) : ℚ)) := by
 have hm : 1 <= m := by have := hp.two_le; omega
 let N : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := 𝒿         fun i j => (M'_odd m * V_sub_odd m) i j / target_odd m j
 have hN_mul : N * 𝒺               (target_odd m) = M'_odd m * V_sub_odd m := by
   ext i j
   simp only [𝓗,N,𝒤]
   exact 𝓪 (odd_col_dvd m i j)
 have htarget_prod :
     ∏ j : Fin (2 * m), target_odd m j = (2 : ℤ) ^ m * ∏ j : Fin (2 * m), colScale_odd m j := by
   have hpt : ∀ j : Fin (2 * m), target_odd m j = (if Even (j.val + 1) then (1 : ℤ) else 2) * colScale_odd m j := by
     intro j
     by_cases hj : Even (j.val + 1) <;> simp [target_odd,colScale_odd,hj]
   simp_rw [hpt,𝕙,prod_parity_odd]
 have htarget_ne : ∏ j : Fin (2 * m), target_odd m j ≠ 0 := by
   apply ne_of_gt
   apply ĥ
   intro j _
   by_cases hj : Even (j.val + 1)
   . simp only [target_odd,hj,↓reduceIte]
     exact_mod_cast 𝓆 (j.val + 1)
   . simp only [target_odd,hj,↓reduceIte]
     exact_mod_cast 𝕗 (by decide) (𝓆 (j.val + 1))
 have hN_det : N.det = (E0_odd m).det := by
   apply mul_right_cancel₀ htarget_ne
   calc N.det * ∏ j : Fin (2 * m), target_odd m j
       = (N * 𝒺 (target_odd m)).det := by rw [𝒶,𝔭]
     _ = (M'_odd m * V_sub_odd m).det := by rw [hN_mul]
     _ = (M'_odd m).det * (V_sub_odd m).det := 𝒶 _ _
     _ = (2 : ℤ) ^ m * (E0_odd m).det * (∏ j : Fin (2 * m), colScale_odd m j) * 1 := by simp only [M'_odd,𝒶             ,𝔭                  ,prod_rowScale_odd,V_sub_odd_det]
     _ = (E0_odd m).det * ((2 : ℤ) ^ m * ∏ j : Fin (2 * m), colScale_odd m j) := by ring
     _ = (E0_odd m).det * ∏ j : Fin (2 * m), target_odd m j := by rw [<- htarget_prod]
 have hN_unit : IsUnit N.det := hN_det.symm ▸ E0_odd_det_isUnit m
 let U_sub : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := N⁻¹
 have hU_sub_mul : U_sub * N = 1 := Ā N hN_unit
 have hU_sub_unit : IsUnit U_sub.det := isUnit_of_mul_eq_one U_sub.det N.det (by rw [<- 𝒶,hU_sub_mul,𝓠])
 have hsub_eq : U_sub * M'_odd m * V_sub_odd m = 𝒺 (target_odd m) := by
   calc U_sub * M'_odd m * V_sub_odd m
       = U_sub * (M'_odd m * V_sub_odd m) := 𝒱 _ _ _
     _ = U_sub * (N * 𝒺 (target_odd m)) := by rw [<- hN_mul]
     _ = (U_sub * N) * 𝒺 (target_odd m) := (𝒱 _ _ _).symm
     _ = 𝒺 (target_odd m) := by rw [hU_sub_mul,𝖌]
 let J : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := 𝒿         fun s r => if s.val = 2 * m + 1 - 1 - r.val then 1 else 0
 let U_sign : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := 𝒺               (Fin.cases ((-1 : ℤ) ^ m) (fun _ => 1))
 let v0 : Fin (2 * m + 1) -> ℤ := fun j => (2 * m + 1 : ℤ) * (j.val.factorial : ℤ) * (𝒜 m j.val : ℤ)
 let V_elim : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := 𝒿 fun i j => (if i = j then 1 else 0) - (if i = 0 /\ j ≠ 0 then v0 j else 0)
 have hMfull :
     U_sign.map (𝒸 : ℤ -> ℚ) * ((B₁_odd m).map (𝒸 : ℤ -> ℚ) * D_mat (2 * m + 1) * ((B₂_mat (2 * m + 1)).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) * V_elim.map (𝒸 : ℤ -> ℚ) =
     (liftBlock (M'_odd m)).map (𝒸 : ℤ -> ℚ) := by
   have hrev :
       ((B₁_odd m).map (𝒸 : ℤ -> ℚ) * D_mat (2 * m + 1) * ((B₂_mat (2 * m + 1)).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) = 𝒿 fun i r =>
         ∑ k : Fin (2 * m + 1), (B₁_odd m i k : ℚ) * ((-1 : ℚ) ^ k.val * ((r.val.factorial : ℚ) / (Nat.gcd r.val (2 * m + 1) : ℚ)) * (𝒜 (2 * m - k.val) r.val : ℚ)) := by
     rw [D_mat,mul_diag_mul_transpose_mul_rev]
     ext i r
     simp only [𝒤,B₂_mat]
     refine 𝒠 rfl fun k _ => ?_
     rw [mul_assoc]
     congr 1
     have hsub : 2 * m + 1 - 1 = 2 * m := by omega
     have hDB := D_B2_entry (2 * m + 1) k.val r.val k.isLt r.isLt
     simp only [hsub] at hDB
     exact hDB
   have hM1 : ∀ (i r : Fin (2 * m + 1)), (U_sign.map (𝒸 : ℤ -> ℚ) * ((B₁_odd m).map (𝒸 : ℤ -> ℚ) * D_mat (2 * m + 1) * ((B₂_mat (2 * m + 1)).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ))) i r = Fin.cases
         (Fin.cases (1 : ℚ) (fun r' => (v0 r'.succ : ℚ)) r)
         (fun i' => Fin.cases (0 : ℚ) (fun r' => (M'_odd m i' r' : ℚ)) r)
         i := by
     intro i r
     rw [hrev]
     have hUsign_map : U_sign.map (𝒸 : ℤ -> ℚ) = 𝒺 (Fin.cases ((-1 : ℚ) ^ m) (fun _ => (1 : ℚ))) := by
       ext a b
       by_cases hab : a = b
       . subst hab
         simp only [U_sign,𝓥,𝕕]
         refine Fin.cases ?_ ?_ a <;> simp
       . simp only [U_sign,𝓥,Matrix.diagonal_apply_ne _ hab,ă]
     rw [hUsign_map,𝓓,𝒤]
     let f : Fin (2 * m + 1) -> Fin (2 * m + 1) -> ℚ := fun r k =>
       (-1 : ℚ) ^ k.val * ((r.val.factorial : ℚ) / (Nat.gcd r.val (2 * m + 1) : ℚ)) * (𝒜 (2 * m - k.val) r.val : ℚ)
     change Fin.cases ((-1 : ℚ) ^ m) (fun _ => (1 : ℚ)) i * (∑ k : Fin (2 * m + 1), (B₁_odd m i k : ℚ) * f r k) = _
     refine Fin.cases ?_ ?_ i
     . simp only [Fin.cases_zero]
       have hrow0 : ∀ r : Fin (2 * m + 1), ∑ k : Fin (2 * m + 1), (B₁_odd m 0 k : ℚ) * f r k = (2 * m + 1 : ℚ) * f r ⟨m, by omega⟩ := by
         intro r0
         have hB0 : ∀ k : Fin (2 * m + 1), (B₁_odd m 0 k : ℚ) * f r0 k = (if k.val = m then (2 * m + 1 : ℚ) else 0) * f r0 k := by
           intro k
           by_cases hk : k.val = m <;> simp [B₁_odd,hk]
         simp_rw [hB0]
         exact sum_ite_val_eq m (by omega) (2 * m + 1 : ℚ) (f r0)
       rw [hrow0]
       refine Fin.cases ?_ ?_ r
       . simp only [Fin.cases_zero,f,Fin.val_zero,ġ,𝕊, ĩ,𝔍,mul_one]
         have hne : (2 * m + 1 : ℚ) ≠ 0 := by positivity
         have hsign : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [<- mul_pow]; norm_num
         calc (-1 : ℚ) ^ m * ((2 * m + 1 : ℚ) * ((-1 : ℚ) ^ m * (1 / ((2 * m + 1 : ℕ) : ℚ))))
             = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * ((2 * m + 1 : ℚ) / (2 * m + 1 : ℚ)) := by push_cast; ring
           _ = 1 := by rw [hsign,div_self hne,one_mul]
       . intro r'
         simp only [Fin.cases_succ,f,Fin.val_succ,v0]
         have hcop : Nat.gcd (r'.val + 1) (2 * m + 1) = 1 := by
           have hndvd : ¬ (2 * m + 1) ∣ (r'.val + 1) := 𝔃 (by omega) (by omega)
           exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
         have hsubm : 2 * m - m = m := by omega
         rw [hcop,hsubm]
         push_cast
         calc (-1 : ℚ) ^ m * ((2 * (m : ℚ) + 1) * ((-1 : ℚ) ^ m * (((r'.val + 1).factorial : ℚ) / 1) * (𝒜 m (r'.val + 1) : ℚ)))
             = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * ((2 * (m : ℚ) + 1) * ((r'.val + 1).factorial : ℚ) * (𝒜 m (r'.val + 1) : ℚ)) := by ring
           _ = (2 * (m : ℚ) + 1) * ((r'.val + 1).factorial : ℚ) * (𝒜          m (r'.val + 1) : ℚ) := by
               have hsign' : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [<- mul_pow]; norm_num
               rw [hsign',one_mul]
     . intro i'
       simp only [Fin.cases_succ,one_mul]
       by_cases hi : i'.val < m
       . have hrow : ∀ r0 : Fin (2 * m + 1), ∑ k : Fin (2 * m + 1), (B₁_odd m i'.succ k : ℚ) * f r0 k = f r0 ⟨i'.val, by omega⟩ - f r0 ⟨2 * m - i'.val, by omega⟩ := by
           intro r0
           have hB : ∀ k : Fin (2 * m + 1), (B₁_odd m i'.succ k : ℚ) * f r0 k = (if k.val = i'.val then (1 : ℚ) else 0) * f r0 k -
                 (if k.val = 2 * m - i'.val then (1 : ℚ) else 0) * f r0 k := by
             intro k
             have hne0 : i'.succ.val ≠ 0 := by simp
             have hle : i'.succ.val <= m := by simp; omega
             have hsub1 : i'.succ.val - 1 = i'.val := by simp
             simp only [B₁_odd,𝒤,hne0,↓reduceIte,hle,hsub1,𝔞,sub_mul]
             congr 1
             . by_cases hk : k.val = i'.val <;> simp [hk]
             . by_cases hk : k.val = 2 * m - i'.val <;> simp [hk]
           simp_rw [hB,𝒹]
           rw [sum_ite_val_eq i'.val (by omega) 1 (f r0), sum_ite_val_eq (2 * m - i'.val) (by omega) 1 (f r0),one_mul,one_mul]
         rw [hrow]
         have hsign_eq : (-1 : ℚ) ^ (2 * m - i'.val) = (-1 : ℚ) ^ i'.val := by
           have h := neg_one_pow_sub_even m i'.val (by omega)
           exact_mod_cast h
         refine Fin.cases ?_ ?_ r
         . simp only [Fin.cases_zero,f,Fin.val_zero,𝔍,𝕊, mul_one,hsign_eq,sub_self]
         . intro r'
           simp only [Fin.cases_succ,f,Fin.val_succ,M'_odd,𝓗, 𝓓,rowScale_odd,colScale_odd,E0_odd,E0_odd_entry, 𝒤,hi,↓reduceIte,one_mul]
           have hcop : Nat.gcd (r'.val + 1) (2 * m + 1) = 1 := by
             have hndvd : ¬ (2 * m + 1) ∣ (r'.val + 1) := 𝔃 (by omega) (by omega)
             exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
           have hsub2 : 2 * m - (2 * m - i'.val) = i'.val := by omega
           rw [hcop,hsub2,hsign_eq]
           push_cast
           ring
       . set j := i'.val - m with hj_def
         have hrow : ∀ r0 : Fin (2 * m + 1), ∑ k : Fin (2 * m + 1), (B₁_odd m i'.succ k : ℚ) * f r0 k = 2 * f r0 ⟨j, by omega⟩ - 2 * (((-1 : ℤ) ^ (j + m) : ℤ) : ℚ) * f r0 ⟨m, by omega⟩ := by
           intro r0
           have hB : ∀ k : Fin (2 * m + 1), (B₁_odd m i'.succ k : ℚ) * f r0 k = (if k.val = j then (2 : ℚ) else 0) * f r0 k -
                 (if k.val = m then (2 * (((-1 : ℤ) ^ (j + m) : ℤ) : ℚ)) else 0) * f r0 k := by
             intro k
             have hne0 : i'.succ.val ≠ 0 := by simp
             have hgt : ¬ i'.succ.val <= m := by simp; omega
             have hsub1 : i'.succ.val - 1 - m = j := by simp [hj_def]
             simp only [B₁_odd,𝒤,hne0,↓reduceIte,hgt,hsub1,𝔞,sub_mul]
             congr 1
             . by_cases hk : k.val = j <;> simp [hk]
             . by_cases hk : k.val = m <;> simp [hk]
           simp_rw [hB,𝒹]
           rw [sum_ite_val_eq j (by omega) 2 (f r0), sum_ite_val_eq m (by omega) (2 * (((-1 : ℤ) ^ (j + m) : ℤ) : ℚ)) (f r0)]
         rw [hrow]
         have hsign_eq : (((-1 : ℤ) ^ (j + m) : ℤ) : ℚ) * (-1 : ℚ) ^ m = (-1 : ℚ) ^ j := by
           push_cast
           rw [pow_add,mul_assoc,<- mul_pow]
           norm_num
         refine Fin.cases ?_ ?_ r
         . simp only [Fin.cases_zero,f,Fin.val_zero,𝔍,𝕊,mul_one]
           calc 2 * ((-1 : ℚ) ^ j * ((Ă 0 : ℚ) / (Nat.gcd 0 (2 * m + 1) : ℚ))) -
                 2 * (((-1 : ℤ) ^ (j + m) : ℤ) : ℚ) * ((-1 : ℚ) ^ m * ((Ă 0 : ℚ) / (Nat.gcd 0 (2 * m + 1) : ℚ)))
               = 2 * (((-1 : ℚ) ^ j - (((-1 : ℤ) ^ (j + m) : ℤ) : ℚ) * (-1 : ℚ) ^ m) * ((Ă 0 : ℚ) / (Nat.gcd 0 (2 * m + 1) : ℚ))) := by ring
             _ = 0 := by rw [hsign_eq,sub_self,zero_mul,mul_zero]
         . intro r'
           simp only [Fin.cases_succ,f,Fin.val_succ,M'_odd,𝓗, 𝓓,rowScale_odd,colScale_odd,E0_odd,E0_odd_entry, 𝒤,hi,↓reduceIte,<- hj_def]
           have hcop : Nat.gcd (r'.val + 1) (2 * m + 1) = 1 := by
             have hndvd : ¬ (2 * m + 1) ∣ (r'.val + 1) := 𝔃 (by omega) (by omega)
             exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
           have hsubm : 2 * m - m = m := by omega
           rw [hcop,hsubm]
           have hsign' : (-1 : ℚ) ^ (j + m) * (-1 : ℚ) ^ m = (-1 : ℚ) ^ j := by rw [pow_add,mul_assoc,<- mul_pow]; norm_num
           push_cast
           calc 2 * ((-1 : ℚ) ^ j * (((r'.val + 1).factorial : ℚ) / 1) * (𝒜          (2 * m - j) (r'.val + 1) : ℚ)) -
                 2 * (-1 : ℚ) ^ (j + m) * ((-1 : ℚ) ^ m * (((r'.val + 1).factorial : ℚ) / 1) * (𝒜 m (r'.val + 1) : ℚ))
               = 2 * (-1 : ℚ) ^ j * ((r'.val + 1).factorial : ℚ) * (𝒜 (2 * m - j) (r'.val + 1) : ℚ) -
                 2 * ((-1 : ℚ) ^ (j + m) * (-1 : ℚ) ^ m) * ((r'.val + 1).factorial : ℚ) * (𝒜 m (r'.val + 1) : ℚ) := by ring
             _ = 2 * ((-1 : ℚ) ^ j * ((𝒜          (2 * m - j) (r'.val + 1) : ℚ) -
                     (𝒜          m (r'.val + 1) : ℚ))) *
                   ((r'.val + 1).factorial : ℚ) := by rw [hsign']; ring
   ext i j
   simp only [𝒨,hM1,V_elim,𝓥,𝒤,𝔞, ń,𝔹,ă]
   simp_rw [mul_sub,𝒹]
   have hsum1 : ∑ k : Fin (2 * m + 1), Fin.cases (Fin.cases (1 : ℚ) (fun r' => (v0 r'.succ : ℚ)) k)
         (fun i' => Fin.cases (0 : ℚ) (fun r' => (M'_odd m i' r' : ℚ)) k) i *
       (if k = j then (1 : ℚ) else 0) =
       Fin.cases (Fin.cases (1 : ℚ) (fun r' => (v0 r'.succ : ℚ)) j)
         (fun i' => Fin.cases (0 : ℚ) (fun r' => (M'_odd m i' r' : ℚ)) j) i := by
     rw [𝒦 j]
     . simp
     . intro k _ hk; simp [hk]
     . intro h; exact absurd (𝒣 _) h
   have hsum2 : ∑ k : Fin (2 * m + 1), Fin.cases (Fin.cases (1 : ℚ) (fun r' => (v0 r'.succ : ℚ)) k)
         (fun i' => Fin.cases (0 : ℚ) (fun r' => (M'_odd m i' r' : ℚ)) k) i *
       (if k = 0 /\ j ≠ 0 then (v0 j : ℚ) else 0) =
       Fin.cases (1 : ℚ) (fun _ => 0) i * (if j ≠ 0 then (v0 j : ℚ) else 0) := by
     rw [𝒦 (0 : Fin (2 * m + 1))]
     . refine Fin.cases ?_ ?_ i <;> simp
     . intro k _ hk; simp [hk]
     . intro h; exact absurd (𝒣 _) h
   rw [hsum1,hsum2]
   refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [liftBlock]
 refine ⟨liftBlock U_sub * U_sign, J * V_elim * liftBlock (V_sub_odd m), ?_, ?_, ?_⟩
 . rw [𝒶,liftBlock_det]
   refine hU_sub_unit.mul ?_
   rw [𝔭,Fin.prod_univ_succ]
   simp only [Fin.cases_zero,Fin.cases_succ,𝔿,mul_one]
   exact neg_one_pow_isUnit m
 . rw [𝒶,𝒶,liftBlock_det,V_sub_odd_det,mul_one]
   exact (revMat_det_isUnit (2 * m + 1)).mul (elimRow0_det_isUnit v0)
 . rw [map_intCast_mul,map_intCast_mul,map_intCast_mul]
   have hassoc :
       (liftBlock U_sub).map (𝒸 : ℤ -> ℚ) * U_sign.map (𝒸 : ℤ -> ℚ) * ((B₁_odd m).map (𝒸 : ℤ -> ℚ) * D_mat (2 * m + 1) * ((B₂_mat (2 * m + 1)).map (𝒸 : ℤ -> ℚ))ᵀ) * (J.map (𝒸 : ℤ -> ℚ) * V_elim.map (𝒸 : ℤ -> ℚ) * (liftBlock (V_sub_odd m)).map (𝒸 : ℤ -> ℚ)) =
       (liftBlock U_sub).map (𝒸 : ℤ -> ℚ) * (U_sign.map (𝒸 : ℤ -> ℚ) * ((B₁_odd m).map (𝒸 : ℤ -> ℚ) * D_mat (2 * m + 1) * ((B₂_mat (2 * m + 1)).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) * V_elim.map (𝒸 : ℤ -> ℚ)) * (liftBlock (V_sub_odd m)).map (𝒸 : ℤ -> ℚ) := by
     simp only [𝒱]
   rw [hassoc,hMfull,<- map_intCast_mul,<- map_intCast_mul,liftBlock_mul,liftBlock_mul, hsub_eq,liftBlock_diagonal]
   ext i j
   by_cases hij : i = j
   . subst hij
     refine Fin.cases ?_ ?_ i
     . simp
     . intro i'
       simp only [𝓥,𝕕,Fin.cases_succ,target_odd, Fin.val_succ]
       by_cases hev : Even (i'.val + 1) <;> simp [hev]
   . simp [hij]
lemma gcd_even_two_mul_prime (p t : ℕ) (hp : p.Prime) (ht1 : 1 <= t) (ht2 : t < p) :
   Nat.gcd (2 * t) (2 * p) = 2 := by
 rw [ı]
 have hndvd : ¬ p ∣ t := 𝔃 ht1 ht2
 have hcop : Nat.gcd t p = 1 := (hp.coprime_iff_not_dvd.mpr hndvd).symm
 rw [hcop,mul_one]
lemma gcd_odd_ne_two_mul_prime (p r : ℕ) (hp : p.Prime) (hr1 : 1 <= r) (hr2 : r < 2 * p)
   (hodd : Odd r) (hne : r ≠ p) :
   Nat.gcd r (2 * p) = 1 := by
 have h2 : ę 2 r := by
   apply Ĺ.coprime_iff_not_dvd.mpr
   have hr_mod := 𝔒.mp hodd
   omega
 have hp' : ę p r := by
   apply hp.coprime_iff_not_dvd.mpr
   rintro ⟨k, hk⟩
   have hk1 : k = 1 := by nlinarith
   rw [hk1,mul_one] at hk
   exact hne hk
 exact (h2.mul_left hp').symm
lemma rScale_two_mul_prime_even (p t : ℕ) (hp : p.Prime) (ht1 : 1 <= t) (ht2 : t < p) :
   2 * rScale (2 * p) (2 * t) = (2 * t).factorial := by
 rw [rScale,gcd_even_two_mul_prime p t hp ht1 ht2]
 have h2dvd : 2 ∣ (2 * t).factorial := by exact (dvd_mul_right 2 t).trans (Ī (by omega) le_rfl)
 exact 𝕇 h2dvd
lemma rScale_two_mul_prime_self (p : ℕ) (hp : 1 <= p) :
   rScale (2 * p) p = (p - 1).factorial := by
 rw [rScale,ĵ (dvd_mul_left p 2)]
 cases p with
 | zero => omega
 | succ p' =>
   simp only [𝓢,𝕽]
   exact Nat.mul_div_cancel_left _ (𝕿 p')
lemma rScale_two_mul_prime_odd_ne (p r : ℕ) (hp : p.Prime) (hr1 : 1 <= r) (hr2 : r < 2 * p)
   (hodd : Odd r) (hne : r ≠ p) :
   rScale (2 * p) r = r.factorial := by
 rw [rScale,gcd_odd_ne_two_mul_prime p r hp hr1 hr2 hodd hne,Nat.div_one]
lemma rScale_odd_dvd_even (p b t : ℕ) (hp : p.Prime) (hbt : b < t) (htp : t < p) :
   rScale (2 * p) (2 * b + 1) ∣ rScale (2 * p) (2 * t) := by
 have h1 : rScale (2 * p) (2 * b + 1) ∣ (2 * b + 1).factorial := by
   refine ⟨Nat.gcd (2 * b + 1) (2 * p), ?_⟩
   exact (𝔟 (gcd_dvd_factorial_of_pos (2 * p) (2 * b + 1) (by omega))).symm
 have h2 : (2 * b + 1).factorial ∣ (2 * t - 1).factorial := 𝓋 (by omega)
 have h3 : (2 * t - 1).factorial ∣ rScale (2 * p) (2 * t) := by
   have heq : 2 * rScale (2 * p) (2 * t) = (2 * t).factorial := rScale_two_mul_prime_even p t hp (by omega) htp
   have hfac : (2 * t).factorial = 2 * (t * (2 * t - 1).factorial) := by
     have hpos : 2 * t = (2 * t - 1) + 1 := by omega
     conv_lhs => rw [hpos,𝓢]
     rw [<- hpos]
     ring
   have hdiv : rScale (2 * p) (2 * t) = t * (2 * t - 1).factorial := by omega
   rw [hdiv]
   exact dvd_mul_left _ _
 exact h1.trans (h2.trans h3)
def E0_even_entry (p' : ℕ) (i : Fin (2 * p' + 1)) (r : ℕ) : ℤ :=
 if i.val < p' + 1 then
   let j := i.val
   (-1 : ℤ) ^ j * ((𝒜 (2 * p' + 1 - j) r : ℤ) - (𝒜 j r : ℤ))
 else
   let j := i.val - p'
   (-1 : ℤ) ^ j * ((𝒜 (2 * p' + 1 - j) r : ℤ) - (𝒜 (2 * p' + 1) r : ℤ))
def E0_even (p' : ℕ) : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿 fun i col => E0_even_entry p' i (col.val + 1)
def rowScale_even (p' : ℕ) (i : Fin (2 * p' + 1)) : ℤ :=
 if i.val < p' + 1 then 1 else 2
def colScale_even (p' : ℕ) (j : Fin (2 * p' + 1)) : ℤ := (rScale (2 * (p' + 1)) (j.val + 1) : ℤ)
def target_even (p' : ℕ) (j : Fin (2 * p' + 1)) : ℤ := ((if j.val + 1 = p' + 1 then p'.factorial else (j.val + 1).factorial : ℕ) : ℤ)
def M'_even (p' : ℕ) : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒺 (rowScale_even p') * E0_even p' * 𝒺 (colScale_even p')
def V_sub_even (p' : ℕ) : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿 fun row col =>
   (if row = col then 1 else 0) -
     if Odd col.val /\ Even row.val /\ row.val < col.val then
       let t := (col.val + 1) / 2
       let b := row.val / 2
       ((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * ((rScale (2 * (p' + 1)) (2 * t) / rScale (2 * (p' + 1)) (2 * b + 1) : ℕ) : ℤ)
     else 0
lemma V_sub_even_det (p' : ℕ) : (V_sub_even p').det = 1 := by
 rw [det_upper_triangular (V_sub_even p')]
 . apply 𝕈
   intro i _
   simp [V_sub_even]
 . intro i j hij
   have hne : i ≠ j := ne_of_gt hij
   have hlt : ¬ i.val < j.val := not_lt.mpr (le_of_lt hij)
   simp only [V_sub_even,𝒤,hne,hlt,and_false,↓reduceIte,sub_zero]
lemma E0_even_det_isUnit (p' : ℕ) (hp' : 2 <= p') : IsUnit (E0_even p').det := by
 let c : Fin (2 * p' + 1 + 1) := ⟨2 * p' + 1, by omega⟩
 let Psub : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿         fun i j => (𝒜          (c.succAbove i).val (j.val + 1) : ℤ) - (𝒜          c.val (j.val + 1) : ℤ)
 have hPsub_unit : IsUnit Psub.det := pascal_submatrix_det_isUnit c
 let A : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿 fun i k => (if i = k then 1 else 0) - (if 1 <= i.val /\ i.val <= p' /\ k.val = i.val + p' then 1 else 0)
 let A' : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿 fun i k => (if i = k then 1 else 0) + (if 1 <= i.val /\ i.val <= p' /\ k.val = i.val + p' then 1 else 0)
 have hAA' : A * A' = 1 := by
   ext i l
   simp only [𝒨,A,A',𝒤,𝓑]
   simp_rw [sub_mul,𝒹]
   rw [sum_ite_eq_one_mul i]
   have hsum : ∑ x : Fin (2 * p' + 1), (if 1 <= i.val /\ i.val <= p' /\ x.val = i.val + p' then (1 : ℤ) else 0) * ((if x = l then 1 else 0) + (if 1 <= x.val /\ x.val <= p' /\ l.val = x.val + p' then 1 else 0)) =
       if 1 <= i.val /\ i.val <= p' /\ l.val = i.val + p' then 1 else 0 := by
     by_cases hi : 1 <= i.val /\ i.val <= p'
     . rw [𝒦 ⟨i.val + p',by omega⟩]
       . have hgt : ¬ i.val + p' <= p' := by omega
         by_cases hl : l.val = i.val + p'
         . have hfeq : (⟨i.val + p', by omega⟩ : Fin (2 * p' + 1)) = l := Fin.ext hl.symm
           simp [hi,hl,hfeq,hgt]
         . have hfne : (⟨i.val + p', by omega⟩ : Fin (2 * p' + 1)) ≠ l :=
             fun h => hl (congrArg Fin.val h).symm
           simp [hi,hl,hfne,hgt]
       . intro x _ hx
         have hne : x.val ≠ i.val + p' := fun h => hx (Fin.ext h)
         simp [hne]
       . intro h; exact absurd (𝒣 _) h
     . have hfalse : ∀ y : ℕ, ¬ (1 <= i.val /\ i.val <= p' /\ y = i.val + p') :=
         fun _ h => hi ⟨h.1, h.2.1⟩
       simp [hfalse]
   rw [hsum]
   ring
 have hA_unit : IsUnit A.det := isUnit_of_mul_eq_one A.det A'.det (by rw [<- 𝒶,hAA',𝓠])
 let σ : Fin (2 * p' + 1) -> Fin (2 * p' + 1) := fun i => if h : i.val < p' + 1 then i else ⟨3 * p' + 1 - i.val, by omega⟩
 have hσ_invol : ∀ i : Fin (2 * p' + 1), σ (σ i) = i := by
   intro i
   by_cases hi : i.val < p' + 1
   . simp only [σ,hi,↓reduceDIte]
   . simp only [σ,hi,↓reduceDIte]
     have hge : ¬ 3 * p' + 1 - i.val < p' + 1 := by omega
     simp only [hge,↓reduceDIte]
     apply Fin.ext
     dsimp only
     omega
 let Q : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿 fun i k => if σ i = k then 1 else 0
 have hQQ : Q * Q = 1 := by
   ext i j
   simp only [𝒨,Q,𝒤,𝓑]
   rw [𝒦 (σ i)]
   . by_cases hij : i = j
     . subst hij; simp [hσ_invol]
     . have hne : σ (σ i) ≠ j := by rw [hσ_invol]; exact hij
       simp [hne,hij]
   . intro k _ hk; simp [Ne.symm hk]
   . intro h; exact absurd (𝒣 _) h
 have hQ_unit : IsUnit Q.det := isUnit_of_mul_eq_one Q.det Q.det (by rw [<- 𝒶,hQQ,𝓠])
 let sgn : Fin (2 * p' + 1) -> ℤ := fun i => if i.val < p' + 1 then -((-1 : ℤ) ^ i.val) else (-1 : ℤ) ^ (i.val - p')
 let D : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒺 sgn
 have hDD : D * D = 1 := by
   ext i j
   simp only [D,𝓓,𝔾,𝓑]
   by_cases hij : i = j
   . subst hij
     simp only [↓reduceIte,sgn]
     by_cases hi : i.val < p' + 1 <;> simp only [hi,↓reduceIte]
     . rw [neg_mul_neg,<- mul_pow]; norm_num
     . rw [<- mul_pow]; norm_num
   . simp [hij]
 have hD_unit : IsUnit D.det := isUnit_of_mul_eq_one D.det D.det (by rw [<- 𝒶,hDD,𝓠])
 have hfactor : A * E0_even p' = D * Q * Psub := by
   ext i col
   have hLHS : (A * E0_even p') i col =
       if i.val < p' + 1 then
         -((-1 : ℤ) ^ i.val) * ((𝒜 i.val (col.val + 1) : ℤ) - (𝒜 (2 * p' + 1) (col.val + 1) : ℤ))
       else
         (-1 : ℤ) ^ (i.val - p') * ((𝒜 (3 * p' + 1 - i.val) (col.val + 1) : ℤ) -
             (𝒜 (2 * p' + 1) (col.val + 1) : ℤ)) := by
     simp only [𝒨,A,𝒤]
     simp_rw [sub_mul,𝒹]
     rw [sum_ite_eq_one_mul i]
     by_cases hi0 : i.val = 0
     . have h0lt : 0 < p' + 1 := by omega
       have hnot1 : ¬ 1 <= 0 := by omega
       simp only [hi0,hnot1,false_and,↓reduceIte,zero_mul,𝔥,sub_zero, E0_even,E0_even_entry,𝒤,h0lt,ď]
       ring
     . by_cases hi : i.val < p' + 1
       . have hi1 : 1 <= i.val /\ i.val <= p' := by omega
         rw [𝒦 ⟨i.val + p',by omega⟩]
         . have hge : ¬ i.val + p' < p' + 1 := by omega
           simp only [hi1,and_self,↓reduceIte,one_mul,E0_even,E0_even_entry,𝒤, hi,hge]
           have hsub : i.val + p' - p' = i.val := by omega
           rw [hsub]
           ring
         . intro x _ hx
           have hne : x.val ≠ i.val + p' := fun h => hx (Fin.ext h)
           simp [hne]
         . intro h; exact absurd (𝒣 _) h
       . have hnotle : ¬ i.val <= p' := by omega
         simp only [hnotle,false_and,and_false,↓reduceIte,zero_mul,𝔥, sub_zero,E0_even,E0_even_entry,𝒤,hi]
         have hsub : 2 * p' + 1 - (i.val - p') = 3 * p' + 1 - i.val := by omega
         rw [hsub]
   have hRHS : (D * Q * Psub) i col = sgn i * Psub (σ i) col := by
     rw [𝒱,𝓓]
     congr 1
     simp only [𝒨,Q,𝒤]
     rw [𝒦 (σ i)]
     . simp
     . intro k _ hk; simp [Ne.symm hk]
     . intro h; exact absurd (𝒣 _) h
   rw [hLHS,hRHS]
   have hlt_c : (σ i).castSucc < c := by
     simp only [Fin.lt_def,Fin.val_castSucc,c]
     exact (σ i).isLt
   have hsa : (c.succAbove (σ i)).val = (σ i).val := by
     rw [Fin.succAbove_of_castSucc_lt c (σ i) hlt_c]
     rfl
   simp only [Psub,𝒤,hsa]
   by_cases hi : i.val < p' + 1
   . simp only [hi,↓reduceIte,↓reduceDIte,sgn,σ,c]
   . simp only [hi,↓reduceIte,↓reduceDIte,sgn,σ,c]
 have hprod_unit : IsUnit (A.det * (E0_even p').det) := by
   rw [<- 𝒶,hfactor,𝒶,𝒶]
   exact (hD_unit.mul hQ_unit).mul hPsub_unit
 obtain ⟨u, hu⟩ := hprod_unit
 refine isUnit_of_mul_eq_one (E0_even p').det (A.det * ((u⁻¹ : ℤˣ) : ℤ)) ?_
 calc (E0_even p').det * (A.det * ((u⁻¹ : ℤˣ) : ℤ))
     = (A.det * (E0_even p').det) * ((u⁻¹ : ℤˣ) : ℤ) := by ring
   _ = (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) := by rw [<- hu]
   _ = 1 := u.val_inv
lemma even_col_dvd (p' : ℕ) (hp : (p' + 1).Prime) (hodd_p : Odd (p' + 1))
   (i col : Fin (2 * p' + 1)) :
   target_even p' col ∣ (M'_even p' * V_sub_even p') i col := by
 by_cases hodd_col : Odd col.val
 . set t := (col.val + 1) / 2 with ht_def
   have hcol_eq : col.val + 1 = 2 * t := by
     have h := 𝔒.mp hodd_col; omega
   have ht1 : 1 <= t := by omega
   have ht2 : t < p' + 1 := by omega
   have hne_p : col.val + 1 ≠ p' + 1 := by
     have h := 𝔒.mp hodd_p; omega
   have h2scale : 2 * rScale (2 * (p' + 1)) (2 * t) = (2 * t).factorial := rScale_two_mul_prime_even (p' + 1) t hp ht1 ht2
   have hsum_eq : (M'_even p' * V_sub_even p') i col = rowScale_even p' i * (rScale (2 * (p' + 1)) (2 * t) : ℤ) * (E0_even_entry p' i (2 * t) -
           ∑ b ∈ 𝒞 t, ((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * E0_even_entry p' i (2 * b + 1)) := by
     simp only [𝒨,V_sub_even,𝒤]
     simp_rw [mul_sub,𝒹]
     have hdiag : ∑ row : Fin (2 * p' + 1), M'_even p' i row * (if row = col then (1 : ℤ) else 0) = rowScale_even p' i * (rScale (2 * (p' + 1)) (2 * t) : ℤ) * E0_even_entry p' i (2 * t) := by
       rw [𝒦 col]
       . simp only [↓reduceIte,mul_one,M'_even,𝓗,𝓓, colScale_even,E0_even,𝒤,hcol_eq]
         ring
       . intro row _ hrow; simp [hrow]
       . intro h; exact absurd (𝒣 _) h
     rw [hdiag]
     have hoff : ∑ row : Fin (2 * p' + 1), M'_even p' i row * (if Odd col.val /\ Even row.val /\ row.val < col.val then
             ((𝒜 (p' - row.val / 2) ((col.val + 1) / 2 - row.val / 2) % 2 : ℕ) : ℤ) * ((rScale (2 * (p' + 1)) (2 * ((col.val + 1) / 2)) /
                 rScale (2 * (p' + 1)) (2 * (row.val / 2) + 1) : ℕ) : ℤ)
           else 0) =
         rowScale_even p' i * (rScale (2 * (p' + 1)) (2 * t) : ℤ) * ∑ b ∈ 𝒞 t, ((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * E0_even_entry p' i (2 * b + 1) := by
       have hflt : ∑ row : Fin (2 * p' + 1), M'_even p' i row * (if Odd col.val /\ Even row.val /\ row.val < col.val then
               ((𝒜 (p' - row.val / 2) ((col.val + 1) / 2 - row.val / 2) % 2 : ℕ) : ℤ) * ((rScale (2 * (p' + 1)) (2 * ((col.val + 1) / 2)) /
                   rScale (2 * (p' + 1)) (2 * (row.val / 2) + 1) : ℕ) : ℤ)
             else 0) =
           ∑ row ∈ 𝒧.filter
               (fun row : Fin (2 * p' + 1) => Even row.val /\ row.val < 2 * t - 1),
             M'_even p' i row * (((𝒜 (p' - row.val / 2) (t - row.val / 2) % 2 : ℕ) : ℤ) * ((rScale (2 * (p' + 1)) (2 * t) /
                   rScale (2 * (p' + 1)) (2 * (row.val / 2) + 1) : ℕ) : ℤ)) := by
         rw [𝓳]
         refine 𝒠 rfl fun row _ => ?_
         rw [show (col.val + 1) / 2 = t from rfl]
         have hcv : col.val = 2 * t - 1 := by omega
         by_cases hcond : Even row.val /\ row.val < 2 * t - 1
         . have hcond' : Odd col.val /\ Even row.val /\ row.val < col.val := ⟨hodd_col, hcond.1, hcv ▸ hcond.2⟩
           simp only [hcond,hcond',and_self,↓reduceIte]
         . have hcond' : ¬ (Odd col.val /\ Even row.val /\ row.val < col.val) :=
             fun h => hcond ⟨h.2.1, hcv ▸ h.2.2⟩
           simp only [hcond,hcond',↓reduceIte,mul_zero]
       rw [hflt,𝓍]
       refine 𝖅
         (fun row _ => row.val / 2)
         (fun b hb => ⟨2 * b, by simp only [𝒡] at hb; omega⟩)
         ?_ ?_ ?_ ?_ ?_
       . intro row hrow
         simp only [𝒝,𝒣,true_and,𝒡] at hrow ⊢
         have hev_r := 𝓶.mp hrow.1
         omega
       . intro b hb
         simp only [𝒡,𝒝,𝒣,true_and] at hb ⊢
         exact ⟨𝓶.mpr (by omega), by omega⟩
       . intro row hrow
         simp only [𝒝,𝒣,true_and] at hrow
         have hev_r := 𝓶.mp hrow.1
         apply Fin.ext
         dsimp only
         omega
       . intro b _
         dsimp only
         omega
       . intro row hrow
         simp only [𝒝,𝒣,true_and] at hrow
         have hev_r := 𝓶.mp hrow.1
         set b := row.val / 2
         have hr_eq : row.val + 1 = 2 * b + 1 := by omega
         have hdvd := rScale_odd_dvd_even (p' + 1) b t hp (by omega) ht2
         have hcancel : (rScale (2 * (p' + 1)) (2 * b + 1) : ℤ) * ((rScale (2 * (p' + 1)) (2 * t) / rScale (2 * (p' + 1)) (2 * b + 1) : ℕ) : ℤ) = (rScale (2 * (p' + 1)) (2 * t) : ℤ) := by
           exact_mod_cast 𝕇 hdvd
         simp only [M'_even,𝓗,𝓓,colScale_even,E0_even, 𝒤,hr_eq]
         calc rowScale_even p' i * E0_even_entry p' i (2 * b + 1) * (rScale (2 * (p' + 1)) (2 * b + 1) : ℤ) * (((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * ((rScale (2 * (p' + 1)) (2 * t) / rScale (2 * (p' + 1)) (2 * b + 1) : ℕ) : ℤ))
             = rowScale_even p' i * ((rScale (2 * (p' + 1)) (2 * b + 1) : ℤ) * ((rScale (2 * (p' + 1)) (2 * t) / rScale (2 * (p' + 1)) (2 * b + 1) : ℕ) : ℤ)) * (((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * E0_even_entry p' i (2 * b + 1)) := by
               ring
           _ = rowScale_even p' i * (rScale (2 * (p' + 1)) (2 * t) : ℤ) * (((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * E0_even_entry p' i (2 * b + 1)) := by
               rw [hcancel]
     rw [hoff]
   rw [hsum_eq]
   have htarget_eq : target_even p' col = 2 * (rScale (2 * (p' + 1)) (2 * t) : ℤ) := by
     simp only [target_even,hne_p,↓reduceIte]
     rw [hcol_eq]
     exact_mod_cast h2scale.symm
   rw [htarget_eq]
   by_cases hi : i.val < p' + 1
   . simp only [rowScale_even,hi,↓reduceIte,one_mul]
     have h2dvd : (2 : ℤ) ∣ (E0_even_entry p' i (2 * t) -
         ∑ b ∈ 𝒞 t, ((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * E0_even_entry p' i (2 * b + 1)) := by
       apply (𝕾 _ 2).mp
       have hneg1 : (-1 : ZMod 2) = 1 := by decide
       have hE0_zmod : ∀ r : ℕ, (E0_even_entry p' i r : ZMod 2) = (𝒜          (2 * p' + 1 - i.val) r : ZMod 2) + (𝒜          i.val r : ZMod 2) := by
         intro r
         simp only [E0_even_entry,hi,↓reduceIte,𝕣,𝖁, 𝖂,𝔹,𝔞,𝔘,hneg1,one_pow,one_mul]
         rw [sub_eq_add_neg,zmod2_neg]
       rw [𝔞,Ń,hE0_zmod (2 * t),sub_eq_add_neg,zmod2_neg]
       have hsum_zmod :
           ∑ b ∈ 𝒞 t, ((((𝒜 (p' - b) (t - b) % 2 : ℕ) : ℤ) * E0_even_entry p' i (2 * b + 1) : ℤ) : ZMod 2) =
           ∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * ((𝒜 (2 * p' + 1 - i.val) (2 * b + 1) : ZMod 2) + (𝒜 i.val (2 * b + 1) : ZMod 2)) := by
         refine 𝒠 rfl fun b _ => ?_
         rw [𝕣,𝔘,zmod2_natCast_mod,hE0_zmod]
       rw [hsum_zmod]
       rcases 𝕨 i.val with ⟨q, hq⟩ | ⟨q, hq⟩
       . have hi_eq : i.val = 2 * q := by omega
         have h2pi : 2 * p' + 1 - i.val = 2 * (p' - q) + 1 := by omega
         rw [h2pi,hi_eq,choose_two_mul_add_one_even_zmod2,choose_two_mul_even_zmod2]
         have hsum_lucas :
             ∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * ((𝒜 (2 * (p' - q) + 1) (2 * b + 1) : ZMod 2) + (𝒜 (2 * q) (2 * b + 1) : ZMod 2)) =
             ∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * (𝒜 (p' - q) b : ZMod 2) := by
           refine 𝒠 rfl fun b _ => ?_
           rw [choose_two_mul_add_one_odd_zmod2,choose_two_mul_odd_zmod2,add_zero]
         rw [hsum_lucas]
         have hN := newton_choose_zmod2 (p' - q) p' t (by omega)
         rw [𝓻] at hN
         have hsubq : p' - (p' - q) = q := by omega
         have hlast : (𝒜          (p' - t) (t - t) : ZMod 2) * (𝒜          (p' - q) t : ZMod 2) = (𝒜          (p' - q) t : ZMod 2) := by simp
         rw [hsubq,hlast] at hN
         calc ((𝒜          (p' - q) t : ZMod 2) + (𝒜          q t : ZMod 2)) + ∑ b ∈ 𝒞            t, (𝒜          (p' - b) (t - b) : ZMod 2) * (𝒜          (p' - q) b : ZMod 2)
             = (∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * (𝒜 (p' - q) b : ZMod 2) + (𝒜 (p' - q) t : ZMod 2)) + (𝒜 q t : ZMod 2) := by ring
           _ = (𝒜          q t : ZMod 2) + (𝒜          q t : ZMod 2) := by rw [hN]
           _ = 0 := zmod2_add_self _
       . have hi_eq : i.val = 2 * q + 1 := by omega
         have h2pi : 2 * p' + 1 - i.val = 2 * (p' - q) := by omega
         rw [h2pi,hi_eq,choose_two_mul_even_zmod2,choose_two_mul_add_one_even_zmod2]
         have hsum_lucas :
             ∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * ((𝒜 (2 * (p' - q)) (2 * b + 1) : ZMod 2) + (𝒜 (2 * q + 1) (2 * b + 1) : ZMod 2)) =
             ∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * (𝒜 q b : ZMod 2) := by
           refine 𝒠 rfl fun b _ => ?_
           rw [choose_two_mul_odd_zmod2,choose_two_mul_add_one_odd_zmod2,zero_add]
         rw [hsum_lucas]
         have hN := newton_choose_zmod2 q p' t (by omega)
         rw [𝓻] at hN
         have hlast : (𝒜 (p' - t) (t - t) : ZMod 2) * (𝒜 q t : ZMod 2) = (𝒜 q t : ZMod 2) := by simp
         rw [hlast] at hN
         calc ((𝒜          (p' - q) t : ZMod 2) + (𝒜          q t : ZMod 2)) + ∑ b ∈ 𝒞            t, (𝒜          (p' - b) (t - b) : ZMod 2) * (𝒜          q b : ZMod 2)
             = (𝒜 (p' - q) t : ZMod 2) + (∑ b ∈ 𝒞 t, (𝒜 (p' - b) (t - b) : ZMod 2) * (𝒜 q b : ZMod 2) + (𝒜 q t : ZMod 2)) := by ring
           _ = (𝒜          (p' - q) t : ZMod 2) + (𝒜          (p' - q) t : ZMod 2) := by rw [hN]
           _ = 0 := zmod2_add_self _
     obtain ⟨k, hk⟩ := h2dvd
     refine ⟨k, ?_⟩
     rw [hk]; ring
   . simp only [rowScale_even,hi,↓reduceIte]
     exact dvd_mul_right _ _
 . have hmul : (M'_even p' * V_sub_even p') i col = M'_even p' i col := by
     simp only [𝒨,V_sub_even,𝒤,hodd_col,false_and,↓reduceIte, sub_zero]
     rw [𝒦 col]
     . simp
     . intro row _ hrow; simp [hrow]
     . intro h; exact absurd (𝒣 _) h
   rw [hmul]
   simp only [M'_even,𝓗,𝓓,colScale_even]
   have hodd_r : Odd (col.val + 1) := by rw [𝔒] at hodd_col ⊢; omega
   have hcol_eq_target : (rScale (2 * (p' + 1)) (col.val + 1) : ℤ) = target_even p' col := by
     by_cases hp_eq : col.val + 1 = p' + 1
     . simp only [target_even,hp_eq,↓reduceIte]
       have h := rScale_two_mul_prime_self (p' + 1) (by omega)
       simp only [𝕽] at h
       exact_mod_cast h
     . simp only [target_even,hp_eq,↓reduceIte]
       exact_mod_cast rScale_two_mul_prime_odd_ne (p' + 1) (col.val + 1) hp (by omega) (by omega)
         hodd_r hp_eq
   rw [hcol_eq_target]
   exact dvd_mul_left _ _
lemma prod_rowScale_even (p' : ℕ) :
   ∏ i : Fin (2 * p' + 1), rowScale_even p' i = (2 : ℤ) ^ p' := by
 simp only [rowScale_even]
 rw [Fin.prod_univ_eq_prod_range (fun k => if k < p' + 1 then (1 : ℤ) else 2)]
 rw [𝖇,𝔿,one_mul,𝕓]
 congr 1
 have hcard : (𝒞 (2 * p' + 1)).filter (fun k => ¬ k < p' + 1) = Ľ (p' + 1) (2 * p' + 1) := by
   ext k; simp only [𝒝,𝒡,ĭ]; omega
 rw [hcard,ł]; omega
lemma prod_parity_even (p' : ℕ) :
   ∏ j : Fin (2 * p' + 1), (if Even (j.val + 1) then (2 : ℤ) else 1) = (2 : ℤ) ^ p' := by
 rw [Fin.prod_univ_eq_prod_range (fun k => if Even (k + 1) then (2 : ℤ) else 1)]
 induction p' with
 | zero =>
   have h1 : ¬ Even 1 := by decide
   simp [h1]
 | succ p' ih =>
   have h1 : 2 * (p' + 1) + 1 = (2 * p' + 1 + 1) + 1 := by omega
   rw [h1,𝔶,𝔶,ih]
   have he1 : Even (2 * p' + 1 + 1) := by rw [𝓶           ]; omega
   have he2 : ¬ Even (2 * p' + 1 + 1 + 1) := by rw [𝓶           ]; omega
   simp [he1,he2,pow_succ]
theorem snf_core_twice_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
   ∃ (U₀ V₀ : Matrix (Fin (2 * p)) (Fin (2 * p)) ℤ), IsUnit U₀.det /\ IsUnit V₀.det ∧
     U₀.map (𝒸 : ℤ -> ℚ) * ((B₁_even p).map 𝒸 * D_mat (2 * p) * ((B₂_mat (2 * p)).map 𝒸)ᵀ) * V₀.map 𝒸 = 𝒺 (fun k : Fin (2 * p) =>
       ((if k.val = p then (p - 1).factorial else k.val.factorial : ℕ) : ℚ)) := by
 obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
 have hp' : 2 <= p' := by
   have h2 := hp.two_le
   have hmod := 𝔒.mp hodd
   omega
 let N : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := 𝒿 fun i j => (M'_even p' * V_sub_even p') i j / target_even p' j
 have hN_mul : N * 𝒺 (target_even p') = M'_even p' * V_sub_even p' := by
   ext i j
   simp only [𝓗,N,𝒤]
   exact 𝓪 (even_col_dvd p' hp hodd i j)
 have htarget_prod :
     ∏ j : Fin (2 * p' + 1), target_even p' j =
     (2 : ℤ) ^ p' * ∏ j : Fin (2 * p' + 1), colScale_even p' j := by
   have hpt : ∀ j : Fin (2 * p' + 1), target_even p' j = (if Even (j.val + 1) then (2 : ℤ) else 1) * colScale_even p' j := by
     intro j
     by_cases hj : Even (j.val + 1)
     . rcases hj with ⟨t, ht⟩
       have ht_eq : j.val + 1 = 2 * t := by omega
       have hne_p : j.val + 1 ≠ p' + 1 := by
         have hm := 𝔒.mp hodd; omega
       simp only [target_even,colScale_even,hne_p,↓reduceIte]
       rw [ht_eq]
       have hev : Even (2 * t) := ⟨t, by omega⟩
       simp only [hev,↓reduceIte]
       exact_mod_cast (rScale_two_mul_prime_even (p' + 1) t hp (by omega) (by omega)).symm
     . simp only [hj,↓reduceIte,one_mul,colScale_even]
       have hodd_r : Odd (j.val + 1) := by rw [𝓶] at hj; rw [𝔒]; omega
       by_cases hjp : j.val + 1 = p' + 1
       . simp only [target_even,hjp,↓reduceIte]
         have h := rScale_two_mul_prime_self (p' + 1) (by omega)
         simp only [𝕽] at h
         exact_mod_cast h.symm
       . simp only [target_even,hjp,↓reduceIte]
         exact_mod_cast (rScale_two_mul_prime_odd_ne (p' + 1) (j.val + 1) hp (by omega)
           (by omega) hodd_r hjp).symm
   simp_rw [hpt,𝕙,prod_parity_even]
 have htarget_ne : ∏ j : Fin (2 * p' + 1), target_even p' j ≠ 0 := by
   apply ne_of_gt
   apply ĥ
   intro j _
   by_cases hjp : j.val + 1 = p' + 1
   . simp only [target_even,hjp,↓reduceIte]
     exact_mod_cast 𝓆 p'
   . simp only [target_even,hjp,↓reduceIte]
     exact_mod_cast 𝓆 (j.val + 1)
 have hN_det : N.det = (E0_even p').det := by
   apply mul_right_cancel₀ htarget_ne
   calc N.det * ∏ j : Fin (2 * p' + 1), target_even p' j
       = (N * 𝒺 (target_even p')).det := by rw [𝒶,𝔭]
     _ = (M'_even p' * V_sub_even p').det := by rw [hN_mul]
     _ = (M'_even p').det * (V_sub_even p').det := 𝒶 _ _
     _ = (2 : ℤ) ^ p' * (E0_even p').det * (∏ j : Fin (2 * p' + 1), colScale_even p' j) * 1 := by simp only [M'_even,𝒶             ,𝔭                  ,prod_rowScale_even, V_sub_even_det]
     _ = (E0_even p').det * ((2 : ℤ) ^ p' * ∏ j : Fin (2 * p' + 1), colScale_even p' j) := by ring
     _ = (E0_even p').det * ∏ j : Fin (2 * p' + 1), target_even p' j := by rw [<- htarget_prod]
 have hN_unit : IsUnit N.det := hN_det.symm ▸ E0_even_det_isUnit p' hp'
 let U_sub : Matrix (Fin (2 * p' + 1)) (Fin (2 * p' + 1)) ℤ := N⁻¹
 have hU_sub_mul : U_sub * N = 1 := Ā N hN_unit
 have hU_sub_unit : IsUnit U_sub.det := isUnit_of_mul_eq_one U_sub.det N.det (by rw [<- 𝒶,hU_sub_mul,𝓠])
 have hsub_eq : U_sub * M'_even p' * V_sub_even p' = 𝒺 (target_even p') := by
   calc U_sub * M'_even p' * V_sub_even p'
       = U_sub * (M'_even p' * V_sub_even p') := 𝒱 _ _ _
     _ = U_sub * (N * 𝒺 (target_even p')) := by rw [<- hN_mul]
     _ = (U_sub * N) * 𝒺 (target_even p') := (𝒱 _ _ _).symm
     _ = 𝒺 (target_even p') := by rw [hU_sub_mul,𝖌]
 let J : Matrix (Fin (2 * (p' + 1))) (Fin (2 * (p' + 1))) ℤ := 𝒿         fun s r => if s.val = 2 * (p' + 1) - 1 - r.val then 1 else 0
 let v0 : Fin (2 * p' + 1 + 1) -> ℤ := fun j => (2 * (p' + 1) : ℤ) * (rScale (2 * (p' + 1)) j.val : ℤ) * (𝒜          (2 * p' + 1) j.val : ℤ)
 let V_elim : Matrix (Fin (2 * p' + 1 + 1)) (Fin (2 * p' + 1 + 1)) ℤ := 𝒿 fun i j => (if i = j then 1 else 0) - (if i = 0 /\ j ≠ 0 then v0 j else 0)
 have hMfull :
     ((B₁_even (p' + 1)).map (𝒸 : ℤ -> ℚ) * D_mat (2 * (p' + 1)) * ((B₂_mat (2 * (p' + 1))).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) * V_elim.map (𝒸 : ℤ -> ℚ) =
     (liftBlock (M'_even p')).map (𝒸 : ℤ -> ℚ) := by
   have hrev :
       ((B₁_even (p' + 1)).map (𝒸 : ℤ -> ℚ) * D_mat (2 * (p' + 1)) * ((B₂_mat (2 * (p' + 1))).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) = 𝒿 fun i r =>
         ∑ k : Fin (2 * (p' + 1)), (B₁_even (p' + 1) i k : ℚ) * ((-1 : ℚ) ^ k.val * ((r.val.factorial : ℚ) / (Nat.gcd r.val (2 * (p' + 1)) : ℚ)) * (𝒜 (2 * p' + 1 - k.val) r.val : ℚ)) := by
     rw [D_mat,mul_diag_mul_transpose_mul_rev]
     ext i r
     simp only [𝒤,B₂_mat]
     refine 𝒠 rfl fun k _ => ?_
     rw [mul_assoc]
     congr 1
     have hsub : 2 * (p' + 1) - 1 = 2 * p' + 1 := by omega
     have hDB := D_B2_entry (2 * (p' + 1)) k.val r.val k.isLt r.isLt
     simp only [hsub] at hDB
     exact hDB
   have hM1 : ∀ (i r : Fin (2 * p' + 1 + 1)), ((B₁_even (p' + 1)).map (𝒸 : ℤ -> ℚ) * D_mat (2 * (p' + 1)) * ((B₂_mat (2 * (p' + 1))).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) i r = Fin.cases
         (Fin.cases (1 : ℚ) (fun r' => (v0 r'.succ : ℚ)) r)
         (fun i' => Fin.cases (0 : ℚ) (fun r' => (M'_even p' i' r' : ℚ)) r)
         i := by
     intro i r
     rw [hrev,𝒤]
     let f : Fin (2 * p' + 1 + 1) -> Fin (2 * p' + 1 + 1) -> ℚ := fun r k =>
       (-1 : ℚ) ^ k.val * ((r.val.factorial : ℚ) / (Nat.gcd r.val (2 * (p' + 1)) : ℚ)) * (𝒜 (2 * p' + 1 - k.val) r.val : ℚ)
     change (∑ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) i k : ℚ) * f r k) = _
     refine Fin.cases ?_ ?_ i
     . simp only [Fin.cases_zero]
       have hrow0 : ∀ r0 : Fin (2 * p' + 1 + 1), ∑ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) 0 k : ℚ) * f r0 k = (2 * (p' + 1 : ℚ)) * f r0 ⟨0, by omega⟩ := by
         intro r0
         have hB0 : ∀ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) 0 k : ℚ) * f r0 k = (if k.val = 0 then (2 * (p' + 1 : ℚ)) else 0) * f r0 k := by
           intro k
           by_cases hk : k = 0
           . subst hk; simp [B₁_even]
           . have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
             simp [B₁_even,hk,hk']
         simp_rw [hB0]
         exact sum_ite_val_eq 0 (by omega) (2 * (p' + 1 : ℚ)) (f r0)
       rw [hrow0]
       refine Fin.cases ?_ ?_ r
       . simp only [Fin.cases_zero,f,Fin.val_zero,pow_zero,one_mul,ġ, 𝕊,ĩ,𝔍,mul_one]
         have hne : (2 * ((p' : ℚ) + 1)) ≠ 0 := by positivity
         push_cast
         field_simp [hne]
       . intro r'
         simp only [Fin.cases_succ,f,pow_zero,one_mul,ď,v0,Fin.val_succ]
         rw [<- rScale_cast_eq (2 * (p' + 1)) (r'.val + 1) (by omega) (by omega)]
         push_cast
         ring
     . intro i'
       simp only [Fin.cases_succ]
       by_cases hi : i'.val < p' + 1
       . have hrow : ∀ r0 : Fin (2 * p' + 1 + 1), ∑ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) i'.succ k : ℚ) * f r0 k = f r0 ⟨i'.val, by omega⟩ + f r0 ⟨2 * p' + 1 - i'.val, by omega⟩ := by
           intro r0
           have hB : ∀ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) i'.succ k : ℚ) * f r0 k = (if k.val = i'.val then (1 : ℚ) else 0) * f r0 k + (if k.val = 2 * p' + 1 - i'.val then (1 : ℚ) else 0) * f r0 k := by
             intro k
             have hne0 : i'.succ.val ≠ 0 := by simp
             have hle : i'.succ.val <= p' + 1 := by simp; omega
             have hsub1 : i'.succ.val - 1 = i'.val := by simp
             have hsub2 : 2 * (p' + 1) - 1 - i'.val = 2 * p' + 1 - i'.val := by omega
             simp only [B₁_even,𝒤,hne0,↓reduceIte,hle,hsub1,hsub2, Int.cast_add,add_mul]
             congr 1
             . by_cases hk : k.val = i'.val <;> simp [hk]
             . by_cases hk : k.val = 2 * p' + 1 - i'.val <;> simp [hk]
           simp_rw [hB,𝓐]
           rw [sum_ite_val_eq i'.val (by omega) 1 (f r0), sum_ite_val_eq (2 * p' + 1 - i'.val) (by omega) 1 (f r0),one_mul,one_mul]
         rw [hrow]
         have hsign_eq : (-1 : ℚ) ^ (2 * p' + 1 - i'.val) = -((-1 : ℚ) ^ i'.val) := by
           have h := neg_one_pow_sub_odd (p' + 1) i'.val (by omega) (by omega)
           have hsub : 2 * (p' + 1) - 1 - i'.val = 2 * p' + 1 - i'.val := by omega
           rw [hsub] at h
           exact_mod_cast h
         refine Fin.cases ?_ ?_ r
         . simp only [Fin.cases_zero,f,Fin.val_zero,𝔍,𝕊, mul_one,hsign_eq]
           ring
         . intro r'
           simp only [Fin.cases_succ,f,Fin.val_succ,M'_even,𝓗, 𝓓,rowScale_even,colScale_even,E0_even,E0_even_entry, 𝒤,hi,↓reduceIte,one_mul]
           have hsub2 : 2 * p' + 1 - (2 * p' + 1 - i'.val) = i'.val := by omega
           rw [hsub2,hsign_eq,<- rScale_cast_eq (2 * (p' + 1)) (r'.val + 1) (by omega) (by omega)]
           push_cast
           ring
       . set j := i'.val - p' with hj_def
         have hrow : ∀ r0 : Fin (2 * p' + 1 + 1), ∑ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) i'.succ k : ℚ) * f r0 k = 2 * f r0 ⟨j, by omega⟩ - 2 * (((-1 : ℤ) ^ j : ℤ) : ℚ) * f r0 ⟨0, by omega⟩ := by
           intro r0
           have hB : ∀ k : Fin (2 * p' + 1 + 1), (B₁_even (p' + 1) i'.succ k : ℚ) * f r0 k = (if k.val = j then (2 : ℚ) else 0) * f r0 k -
                 (if k.val = 0 then (2 * (((-1 : ℤ) ^ j : ℤ) : ℚ)) else 0) * f r0 k := by
             intro k
             have hne0 : i'.succ.val ≠ 0 := by simp
             have hgt : ¬ i'.succ.val <= p' + 1 := by simp; omega
             have hsub1 : i'.succ.val - (p' + 1) = j := by simp [hj_def]
             simp only [B₁_even,𝒤,hne0,↓reduceIte,hgt,hsub1,𝔞, sub_mul]
             congr 1
             . by_cases hk : k.val = j <;> simp [hk]
             . by_cases hk : k.val = 0 <;> simp [hk]
           simp_rw [hB,𝒹]
           rw [sum_ite_val_eq j (by omega) 2 (f r0), sum_ite_val_eq 0 (by omega) (2 * (((-1 : ℤ) ^ j : ℤ) : ℚ)) (f r0)]
         rw [hrow]
         refine Fin.cases ?_ ?_ r
         . simp only [Fin.cases_zero,f,Fin.val_zero,pow_zero,one_mul,𝔍, 𝕊,mul_one]
           push_cast
           ring
         . intro r'
           simp only [Fin.cases_succ,f,pow_zero,one_mul,ď, Fin.val_succ,M'_even,𝓗,𝓓,rowScale_even, colScale_even,E0_even,E0_even_entry,𝒤,hi,↓reduceIte,<- hj_def]
           rw [<- rScale_cast_eq (2 * (p' + 1)) (r'.val + 1) (by omega) (by omega)]
           push_cast
           ring
   refine Matrix.ext fun (i j : Fin (2 * p' + 1 + 1)) => ?_
   simp only [𝒨,hM1,V_elim,𝓥,𝒤,𝔞, ń,𝔹,ă]
   simp_rw [mul_sub,𝒹]
   trans
       (Fin.cases (Fin.cases (1 : ℚ) (fun r' => (v0 r'.succ : ℚ)) j)
         (fun i' => Fin.cases (0 : ℚ) (fun r' => (M'_even p' i' r' : ℚ)) j) i -
       Fin.cases (1 : ℚ) (fun _ => 0) i * (if j ≠ 0 then (v0 j : ℚ) else 0))
   . congr 1
     . refine (𝒦 j ?_ ?_).trans (by simp)
       . intro k _ hk; simp [hk]
       . intro h; exact absurd (𝒣 _) h
     . refine (𝒦 (0 : Fin (2 * p' + 1 + 1)) ?_ ?_).trans ?_
       . intro k _ hk; simp [hk]
       . intro h; exact absurd (𝒣 _) h
       . refine Fin.cases ?_ ?_ i <;> simp
   . refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [liftBlock]
 refine ⟨liftBlock U_sub, J * V_elim * liftBlock (V_sub_even p'), ?_, ?_, ?_⟩
 . rw [liftBlock_det]
   exact hU_sub_unit
 . rw [𝒶,𝒶,liftBlock_det,V_sub_even_det,mul_one]
   exact (revMat_det_isUnit (2 * (p' + 1))).mul (elimRow0_det_isUnit v0)
 . rw [map_intCast_mul,map_intCast_mul]
   have hassoc :
       (liftBlock U_sub).map (𝒸 : ℤ -> ℚ) * ((B₁_even (p' + 1)).map (𝒸 : ℤ -> ℚ) * D_mat (2 * (p' + 1)) * ((B₂_mat (2 * (p' + 1))).map (𝒸 : ℤ -> ℚ))ᵀ) * (J.map (𝒸 : ℤ -> ℚ) * V_elim.map (𝒸 : ℤ -> ℚ) * (liftBlock (V_sub_even p')).map (𝒸 : ℤ -> ℚ)) =
       (liftBlock U_sub).map (𝒸 : ℤ -> ℚ) * (((B₁_even (p' + 1)).map (𝒸 : ℤ -> ℚ) * D_mat (2 * (p' + 1)) * ((B₂_mat (2 * (p' + 1))).map (𝒸 : ℤ -> ℚ))ᵀ * J.map (𝒸 : ℤ -> ℚ)) * V_elim.map (𝒸 : ℤ -> ℚ)) * (liftBlock (V_sub_even p')).map (𝒸 : ℤ -> ℚ) := by
     simp only [𝒱]
   rw [hassoc,hMfull,<- map_intCast_mul,<- map_intCast_mul,liftBlock_mul,liftBlock_mul, hsub_eq,liftBlock_diagonal]
   ext i j
   by_cases hij : i = j
   . subst hij
     refine Fin.cases (n := 2 * p' + 1) ?_ ?_ i
     . simp
     . intro i'
       simp only [𝓥,𝕕,Fin.cases_succ,target_even, Fin.val_succ]
       by_cases hjp : i'.val + 1 = p' + 1 <;> simp [hjp]
   . simp [hij]
end Mod4
namespace Glue
open Matrix
def matQ {l m : Type*} (A : Matrix l m ℤ) : Matrix l m ℚ := A.map (𝒸 : ℤ -> ℚ)
@[simp] lemma matQ_apply {l m : Type*} (A : Matrix l m ℤ) (i : l) (j : m) :
   matQ A i j = (A i j : ℚ) := rfl
lemma matQ_mul {l m k : Type*} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m k ℤ) :
   matQ (A * B) = matQ A * matQ B := by
 ext i j
 simp [matQ,𝒨]
lemma matQ_transpose {l m : Type*} (A : Matrix l m ℤ) :
   matQ Aᵀ = (matQ A)ᵀ := rfl
noncomputable def equivOfEmbedding {α : Type*} [DecidableEq α] {n : ℕ} (e : Fin n ↪ α) :
   Fin n ⊕ {a : α // a ∉ 𝓹 e} ≃ α :=
 Equiv.ofBijective
   (Sum.elim e Subtype.val)
   ⟨by
     rintro (i | ⟨a, ha⟩) (j | ⟨b, hb⟩) h
     . exact congrArg Sum.inl (e.injective h)
     . exact (hb ⟨i, h⟩).elim
     . exact (ha ⟨j, h.symm⟩).elim
     . exact congrArg Sum.inr (Subtype.ext h),
    by
     intro a
     by_cases h : a ∈ 𝓹 e
     . rcases h with ⟨i, rfl⟩
       exact ⟨Sum.inl i, rfl⟩
     . exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
@[simp] lemma equivOfEmbedding_inl {α : Type*} [DecidableEq α] {n : ℕ}
   (e : Fin n ↪ α) (i : Fin n) : equivOfEmbedding e (Sum.inl i) = e i := rfl
@[simp] lemma equivOfEmbedding_inr {α : Type*} [DecidableEq α] {n : ℕ}
   (e : Fin n ↪ α) (r : {a : α // a ∉ 𝓹 e}) :
   equivOfEmbedding e (Sum.inr r) = r.1 := rfl
noncomputable def liftBlock {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
   (e : Fin n ↪ α) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix α α ℤ := 𝖋 (equivOfEmbedding e) (equivOfEmbedding e)
   (𝕵 A 0 0 (1 : Matrix {a : α // a ∉ 𝓹 e} {a : α // a ∉ 𝓹 e} ℤ))
lemma det_liftBlock {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
   (e : Fin n ↪ α) (A : Matrix (Fin n) (Fin n) ℤ) :
   (liftBlock e A).det = A.det := by
 classical
 unfold liftBlock
 rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,𝓠,mul_one]
theorem assemble_snf {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
   (M : Matrix α α ℤ) (H C : Matrix α (Fin n) ℤ) (D : Matrix (Fin n) (Fin n) ℚ)
   (B₁ B₂ : Matrix (Fin n) (Fin n) ℤ)
   (P₁ P₂ : Matrix α α ℤ) (e₁ e₂ : Fin n ↪ α)
   (U₀ V₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n -> ℕ) (dList : List ℕ)
   (hM : matQ M = matQ H * D * (matQ C)ᵀ)
   (hP₁ : IsUnit P₁.det)
   (hPH₁ : ∀ i j, (P₁ * H) (e₁ i) j = B₁ i j)
   (hPH₀ : ∀ a j, a ∉ 𝓹 e₁ -> (P₁ * H) a j = 0)
   (hP₂ : IsUnit P₂.det)
   (hPC₁ : ∀ i j, (P₂ * C) (e₂ i) j = B₂ i j)
   (hPC₀ : ∀ a j, a ∉ 𝓹 e₂ -> (P₂ * C) a j = 0)
   (hU₀ : IsUnit U₀.det) (hV₀ : IsUnit V₀.det)
   (hCore : matQ U₀ * (matQ B₁ * D * (matQ B₂)ᵀ) * matQ V₀ = 𝒺 (fun k => (d k : ℚ)))
   (hd_pos : ∀ k : Fin n, 0 < d k)
   (hd_list : (𝒧.val.map d) = (dList : Multiset ℕ))
   (hValid : (∀ x ∈ dList, 0 < x) /\ dList.Pairwise (· ∣ ·)) :
   HasSmithNormalForm M dList := by
 classical
 refine ⟨hValid.1, hValid.2, ?_⟩
 have hcard : 𝒪 {a : α // a ∉ 𝓹 e₁} = 𝒪 {a : α // a ∉ 𝓹 e₂} := by
   have h1 := 𝒼 (equivOfEmbedding e₁)
   have h2 := 𝒼 (equivOfEmbedding e₂)
   rw [Fintype.card_sum] at h1 h2
   omega
 let compEquiv : {a : α // a ∉ 𝓹 e₁} ≃ {a : α // a ∉ 𝓹 e₂} := 𝔷 hcard
 let σ : Equiv.Perm α := (equivOfEmbedding e₁).symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) compEquiv).trans
     (equivOfEmbedding e₂))
 let PermM : Matrix α α ℤ := 𝒿 fun a b => if a = σ b then 1 else 0
 have hPermM_det : IsUnit PermM.det := by
   have hPermM_eq : PermM = 𝖋 σ (Equiv.refl α) (1 : Matrix α α ℤ) := by
     ext a b
     simp [PermM,𝕮,𝓑,Equiv.symm_apply_eq]
   rw [hPermM_eq]
   have h1 : (𝖋 σ (Equiv.refl α) (1 : Matrix α α ℤ)).det = (Matrix.submatrix (1 : Matrix α α ℤ) σ.symm id).det := rfl
   rw [h1,Matrix.det_permute,𝓠,mul_one]
   exact Units.isUnit (Equiv.Perm.sign σ.symm)
 let U : Matrix α α ℤ := liftBlock e₁ U₀ * P₁
 let V : Matrix α α ℤ := P₂ᵀ * liftBlock e₂ V₀ * PermM
 let diag : α -> ℕ := fun a =>
   match (equivOfEmbedding e₁).symm a with
   | Sum.inl i => d i
   | Sum.inr _ => 0
 have hU_det : IsUnit U.det := by
   rw [𝒶,det_liftBlock]
   exact hU₀.mul hP₁
 have hV_det : IsUnit V.det := by
   rw [𝒶,𝒶,ċ,det_liftBlock]
   exact (hP₂.mul hV₀).mul hPermM_det
 refine ⟨U, V, diag, hU_det, hV_det, ?_, ?_⟩
 . have hQ : matQ (U * M * V) = matQ (𝒺 (fun a => (diag a : ℤ))) := by
     have hPM : matQ (P₁ * M * P₂ᵀ) = matQ (P₁ * H) * D * (matQ (P₂ * C))ᵀ := by
       rw [matQ_mul,matQ_mul,hM,matQ_mul,matQ_mul,matQ_transpose]
       simp only [𝔩,𝒱]
     have hcore_entry : ∀ x y : α, (matQ (P₁ * H) * D * (matQ (P₂ * C))ᵀ) x y =
           match (equivOfEmbedding e₁).symm x, (equivOfEmbedding e₂).symm y with
           | Sum.inl i, Sum.inl j => (matQ B₁ * D * (matQ B₂)ᵀ) i j
           | _, _ => 0 := by
       intro x y
       cases hx : (equivOfEmbedding e₁).symm x with
       | inr rx =>
         have hxe : x = rx.1 := by
           have := congrArg (equivOfEmbedding e₁) hx
           simpa using this
         rw [hxe]
         simp [𝒨,hPH₀ rx.1 _ rx.2]
       | inl i =>
         have hxe : x = e₁ i := by
           have := congrArg (equivOfEmbedding e₁) hx
           simpa using this
         cases hy : (equivOfEmbedding e₂).symm y with
         | inr ry =>
           have hye : y = ry.1 := by
             have := congrArg (equivOfEmbedding e₂) hy
             simpa using this
           rw [hye]
           simp [𝒨,hPC₀ ry.1 _ ry.2]
         | inl j =>
           have hye : y = e₂ j := by
             have := congrArg (equivOfEmbedding e₂) hy
             simpa using this
           rw [hxe,hye]
           simp [𝒨,hPH₁,hPC₁]
     have hlift1 : ∀ a x : α, matQ (liftBlock e₁ U₀) a x =
           match (equivOfEmbedding e₁).symm a, (equivOfEmbedding e₁).symm x with
           | Sum.inl i, Sum.inl k => (U₀ i k : ℚ)
           | Sum.inr r₁, Sum.inr r₂ => if r₁ = r₂ then 1 else 0
           | _, _ => 0 := by
       intro a x
       simp only [matQ_apply,liftBlock,𝕮,𝕛]
       cases (equivOfEmbedding e₁).symm a <;> cases (equivOfEmbedding e₁).symm x <;>
         simp [𝕵,𝓑]
     have hlift2 : ∀ y b : α, matQ (liftBlock e₂ V₀) y b =
           match (equivOfEmbedding e₂).symm y, (equivOfEmbedding e₂).symm b with
           | Sum.inl k, Sum.inl j => (V₀ k j : ℚ)
           | Sum.inr r₁, Sum.inr r₂ => if r₁ = r₂ then 1 else 0
           | _, _ => 0 := by
       intro y b
       simp only [matQ_apply,liftBlock,𝕮,𝕛]
       cases (equivOfEmbedding e₂).symm y <;> cases (equivOfEmbedding e₂).symm b <;>
         simp [𝕵,𝓑]
     have hmid : ∀ a b : α, matQ (liftBlock e₁ U₀ * P₁ * M * (P₂ᵀ * liftBlock e₂ V₀)) a b =
           match (equivOfEmbedding e₁).symm a, (equivOfEmbedding e₂).symm b with
           | Sum.inl i, Sum.inl j => if i = j then (d i : ℚ) else 0
           | _, _ => 0 := by
       intro a b
       have hrew : liftBlock e₁ U₀ * P₁ * M * (P₂ᵀ * liftBlock e₂ V₀) = liftBlock e₁ U₀ * (P₁ * M * P₂ᵀ) * liftBlock e₂ V₀ := by
         simp only [𝒱]
       rw [hrew,matQ_mul,matQ_mul,hPM]
       rw [𝒨]
       simp_rw [𝒨 (M := matQ (liftBlock e₁ U₀))]
       cases ha : (equivOfEmbedding e₁).symm a with
       | inr ra =>
         apply 𝒬
         intro y _
         apply mul_eq_zero_of_left
         apply 𝒬
         intro x _
         rw [hlift1 a x,ha,hcore_entry x y]
         cases (equivOfEmbedding e₁).symm x <;> simp
       | inl i =>
         cases hb : (equivOfEmbedding e₂).symm b with
         | inr rb =>
           apply 𝒬
           intro y _
           rw [hlift2 y b,hb]
           cases hy : (equivOfEmbedding e₂).symm y with
           | inl k => simp
           | inr ry =>
             apply mul_eq_zero_of_left
             apply 𝒬
             intro x _
             rw [hcore_entry x y,hy]
             cases (equivOfEmbedding e₁).symm x <;> simp
         | inl j =>
           have hsum_y : ∀ y : α, (∑ x : α, matQ (liftBlock e₁ U₀) a x * (matQ (P₁ * H) * D * (matQ (P₂ * C))ᵀ) x y) * matQ (liftBlock e₂ V₀) y b =
               match (equivOfEmbedding e₂).symm y with
               | Sum.inl l =>
                 (∑ k : Fin n, (U₀ i k : ℚ) * (matQ B₁ * D * (matQ B₂)ᵀ) k l) * (V₀ l j : ℚ)
               | Sum.inr _ => 0 := by
             intro y
             rw [hlift2 y b,hb]
             cases hy : (equivOfEmbedding e₂).symm y with
             | inr ry => simp
             | inl l =>
               congr 1
               rw [<- (equivOfEmbedding e₁).sum_comp,𝕦]
               have hzero_inr :
                   ∑ r : {a : α // a ∉ 𝓹 e₁}, matQ (liftBlock e₁ U₀) a (equivOfEmbedding e₁ (Sum.inr r)) * (matQ (P₁ * H) * D * (matQ (P₂ * C))ᵀ)
                       (equivOfEmbedding e₁ (Sum.inr r)) y = 0 := by
                 apply 𝒬
                 intro r _
                 rw [hlift1,ha,Equiv.symm_apply_apply]
                 simp
               rw [hzero_inr,add_zero]
               apply 𝒠 rfl
               intro k _
               rw [hlift1,ha,hcore_entry,Equiv.symm_apply_apply,hy]
           simp_rw [hsum_y]
           rw [<- (equivOfEmbedding e₂).sum_comp,𝕦]
           simp only [Equiv.symm_apply_apply,𝔥,add_zero]
           have hcore_ij := congrFun (congrFun hCore i) j
           simpa [𝒨,𝔾] using hcore_ij
     ext a b
     have hassoc : U * M * V = (liftBlock e₁ U₀ * P₁ * M * (P₂ᵀ * liftBlock e₂ V₀)) * PermM := by simp only [U,V,𝒱]
     rw [hassoc,matQ_mul,𝒨]
     have hPermM_sum : ∑ x : α, matQ (liftBlock e₁ U₀ * P₁ * M * (P₂ᵀ * liftBlock e₂ V₀)) a x * matQ PermM x b = matQ (liftBlock e₁ U₀ * P₁ * M * (P₂ᵀ * liftBlock e₂ V₀)) a (σ b) := by
       rw [𝒦 (σ b)]
       . simp [PermM]
       . intro x _ hx; simp [PermM,hx]
       . intro h; exact (h (𝒣 _)).elim
     rw [hPermM_sum,hmid a (σ b)]
     have hσ_symm : (equivOfEmbedding e₂).symm (σ b) = Equiv.sumCongr (Equiv.refl (Fin n)) compEquiv ((equivOfEmbedding e₁).symm b) := by
       simp [σ]
     rw [hσ_symm]
     simp only [matQ_apply,𝔾,diag]
     cases ha : (equivOfEmbedding e₁).symm a with
     | inr ra =>
       cases hb : (equivOfEmbedding e₁).symm b <;> simp
     | inl i =>
       cases hb : (equivOfEmbedding e₁).symm b with
       | inr rb =>
         have hne : a ≠ b := by intro h; subst h; rw [ha] at hb; cases hb
         simp [hne]
       | inl j =>
         have hab : a = b ↔ i = j := by
           constructor
           . intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
           . intro h; subst h
             exact (equivOfEmbedding e₁).symm.injective (ha.trans hb.symm)
         simp [hab]
   ext a b
   exact Ĥ (α := ℚ) (by simpa [matQ] using congrFun (congrFun hQ a) b)
 . rw [<- hd_list]
   have hmap : (𝒧.val.map diag) = (𝒧.val.map (diag ∘ equivOfEmbedding e₁)) := by
     have : (𝒧 : Finset α).val = (𝒧 : Finset (Fin n ⊕ {a : α // a ∉ 𝓹 e₁})).val.map
           (equivOfEmbedding e₁) := by
       have h := Finset.map_univ_equiv (equivOfEmbedding e₁)
       exact (congrArg ļ h).symm
     rw [this,𝓣]
   rw [hmap]
   have hsum : (𝒧 : Finset (Fin n ⊕ {a : α // a ∉ 𝓹 e₁})).val = (𝒧.val.map Sum.inl) + (𝒧.val.map Sum.inr) := by
     have h : (𝒧 : Finset (Fin n ⊕ {a : α // a ∉ 𝓹 e₁})) = 𝒧.disjSum 𝒧 := by
       ext x; cases x <;> simp
     rw [h]
     rfl
   rw [hsum,𝕔,𝕁,𝓣,𝓣]
   have h1 : (diag ∘ equivOfEmbedding e₁) ∘ Sum.inl = d := by ext i; dsimp [diag]; rw [<- equivOfEmbedding_inl e₁ i,Equiv.symm_apply_apply]
   have h2 : (diag ∘ equivOfEmbedding e₁) ∘ Sum.inr = fun _ => 0 := by ext r; dsimp [diag]; rw [<- equivOfEmbedding_inr e₁ r,Equiv.symm_apply_apply]
   rw [h1,h2]
   have hf1 : 𝕚               (· ≠ 0) (𝒧.val.map           d) = 𝒧.val.map           d := by
     rw [𝔳]
     intro x hx
     rcases 𝕴.mp hx with ⟨i, _, rfl⟩
     exact (hd_pos i).ne'
   have hf2 : 𝕚 (· ≠ 0)
       (𝒧.val.map (fun _ : {a : α // a ∉ 𝓹 e₁} => 0)) = 0 := by
     rw [𝖙]
     intro x hx
     rcases 𝕴.mp hx with ⟨_, _, rfl⟩
     simp
   rw [hf1,hf2,add_zero]
end Glue
lemma fin_univ_map_eq_list_range_map {n : ℕ} (f : ℕ -> ℕ) :
   (𝒧.val.map fun k : Fin n => f k.val) = (((𝖔 n).map f) : Multiset ℕ) := by
 have h : (𝒧 : Finset (Fin n)).val.map Fin.val = ((𝖔 n : List ℕ) : Multiset ℕ) := by
   have h1 : (𝒧 : Finset (Fin n)).val.map Fin.val = (𝒞 n).val := by
     have heq : (𝒧 : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ = 𝒞 n := by
       ext x
       simp only [Finset.mem_map,𝒣,𝕧,true_and, 𝒡]
       exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
     simpa [Finset.map_val] using congrArg ļ heq
   rw [h1]
   rfl
 calc
   (𝒧.val.map fun k : Fin n => f k.val)
       = ((𝒧 : Finset (Fin n)).val.map Fin.val).map f := by rw [𝓣]; rfl
   _ = (((𝖔          n : List ℕ) : Multiset ℕ)).map f := by rw [h]
   _ = (((𝖔          n).map f) : Multiset ℕ) := by rw [Multiset.map_coe]
theorem conjecture_a (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
   ∃ M : Matrix (𝒢             p) (𝒢             p) ℤ, IsActionMatrix (𝓀                        p) M ∧
     HasSmithNormalForm M (snfPrime p) := by
 rcases hodd with ⟨m, rfl⟩
 have hm : 1 <= m := by
   have h2 : 2 <= 2 * m + 1 := hp.two_le
   omega
 obtain ⟨M, hAct, hHDC⟩ := Mod1.actionMatrix_eq_HDC (2 * m + 1) (by omega)
 obtain ⟨R₁, L₁, hR₁, hL₁, hdet₁⟩ := Mod2.exists_H_basis_odd m hm
 obtain ⟨P₁, e₁, hP₁, hPH₁, hPH₀⟩ := Mod2.exists_unimodular_reduction (H_mat (2 * m + 1)) (B₁_odd m) R₁ L₁ hR₁ hL₁ hdet₁
 obtain ⟨R₂, L₂, hR₂, hL₂, hdet₂⟩ := Mod3.exists_C_basis_prime (2 * m + 1) hp ⟨m, rfl⟩
 obtain ⟨P₂, e₂, hP₂, hPC₁, hPC₀⟩ := Mod2.exists_unimodular_reduction (C_mat (2 * m + 1)) (B₂_mat (2 * m + 1)) R₂ L₂ hR₂ hL₂ hdet₂
 obtain ⟨U₀, V₀, hU₀, hV₀, hCore⟩ := Mod4.snf_core_prime m hp
 refine ⟨M, hAct, ?_⟩
 let d : Fin (2 * m + 1) -> ℕ :=
   fun k => if Even k.val then k.val.factorial else 2 * k.val.factorial
 have hd_pos : ∀ k : Fin (2 * m + 1), 0 < d k := by
   intro k
   dsimp only [d]
   split_ifs
   . exact 𝓆 k.val
   . exact 𝕗 (by decide) (𝓆 k.val)
 have hd_list : 𝒧.val.map d = (snfPrime (2 * m + 1) : Multiset ℕ) := fin_univ_map_eq_list_range_map (fun k => if Even k then k.factorial else 2 * k.factorial)
 exact Glue.assemble_snf M (H_mat (2 * m + 1)) (C_mat (2 * m + 1)) (D_mat (2 * m + 1))
   (B₁_odd m) (B₂_mat (2 * m + 1)) P₁ P₂ e₁ e₂ U₀ V₀ d (snfPrime (2 * m + 1))
   hHDC hP₁ hPH₁ hPH₀ hP₂ hPC₁ hPC₀ hU₀ hV₀ hCore hd_pos hd_list
   (Mod4.snfPrime_valid (2 * m + 1) hp)
theorem conjecture_b (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
   ∃ M : Matrix (𝒢 (2 * p)) (𝒢 (2 * p)) ℤ, IsActionMatrix (𝓀 (2 * p)) M ∧
     HasSmithNormalForm M (snfTwicePrime p) := by
 have hp2 : 2 <= p := hp.two_le
 obtain ⟨M, hAct, hHDC⟩ := Mod1.actionMatrix_eq_HDC (2 * p) (by omega)
 obtain ⟨R₁, L₁, hR₁, hL₁, hdet₁⟩ := Mod2.exists_H_basis_even p hp2
 obtain ⟨P₁, e₁, hP₁, hPH₁, hPH₀⟩ := Mod2.exists_unimodular_reduction (H_mat (2 * p)) (B₁_even p) R₁ L₁ hR₁ hL₁ hdet₁
 obtain ⟨R₂, L₂, hR₂, hL₂, hdet₂⟩ := Mod3.exists_C_basis_twice_prime p hp hodd
 obtain ⟨P₂, e₂, hP₂, hPC₁, hPC₀⟩ := Mod2.exists_unimodular_reduction (C_mat (2 * p)) (B₂_mat (2 * p)) R₂ L₂ hR₂ hL₂ hdet₂
 obtain ⟨U₀, V₀, hU₀, hV₀, hCore⟩ := Mod4.snf_core_twice_prime p hp hodd
 refine ⟨M, hAct, ?_⟩
 let d : Fin (2 * p) -> ℕ :=
   fun k => if k.val = p then (p - 1).factorial else k.val.factorial
 have hd_pos : ∀ k : Fin (2 * p), 0 < d k := by
   intro k
   dsimp only [d]
   split_ifs
   . exact 𝓆 (p - 1)
   . exact 𝓆 k.val
 have hd_list : 𝒧.val.map d = (snfTwicePrime p : Multiset ℕ) := fin_univ_map_eq_list_range_map (fun k => if k = p then (p - 1).factorial else k.factorial)
 exact Glue.assemble_snf M (H_mat (2 * p)) (C_mat (2 * p)) (D_mat (2 * p))
   (B₁_even p) (B₂_mat (2 * p)) P₁ P₂ e₁ e₂ U₀ V₀ d (snfTwicePrime p)
   hHDC hP₁ hPH₁ hPH₀ hP₂ hPC₁ hPC₀ hU₀ hV₀ hCore hd_pos hd_list
   (Mod4.snfTwicePrime_valid p hp)
end OMA.P_mo_335226
theorem OMA.solution : type_of% @OMA.S_mo_335226.main := ⟨OMA.P_mo_335226.conjecture_a, OMA.P_mo_335226.conjecture_b⟩
