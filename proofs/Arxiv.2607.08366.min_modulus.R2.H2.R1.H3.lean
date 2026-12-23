import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1
import Mathlib
open Finset renaming mem_erase → 𝒜,mem_filter → 𝒝,mem_powersetCard → 𝒞,disjoint_left → 𝒠,mem_image → 𝒡,not_disjoint_iff → 𝒢,card_erase_of_mem → 𝒣,eq_of_subset_of_card_le → 𝒤,mem_singleton → 𝒥,mem_insert → 𝒦,card_pos → 𝒧,mem_offDiag → 𝒨,card_image_of_injective → 𝒩,sum_pair → 𝒪,mem_insert_of_mem → 𝒬,mem_of_mem_erase → 𝒭,erase_subset → 𝒯,card_union_of_disjoint → 𝒰,card_le_card → 𝒱,card_pair → 𝒲,card_insert_of_notMem → 𝒳,sum_add_distrib → 𝒴,sum_const → 𝒵,card_filter_add_card_filter_not → 𝒶,card_image_of_injOn → 𝒷,sum_congr → 𝒸,one_lt_card → 𝒺,mem_union → 𝒻,union_subset → 𝒽,sum_insert → 𝒾,mem_coe → 𝒿,mem_image_of_mem → 𝓀,range → 𝓁,mem_range → 𝓂,mem_add → 𝓃,mem_biUnion → 𝓄,mem_inter → 𝓅,sum_filter → 𝓆,sum_image → 𝓇,notMem_erase → 𝓈,exists_mem_ne → 𝓉,disjoint_right → 𝓊,mem_product → 𝓋,insert_subset → 𝓌,mem_sdiff → 𝓍,offDiag_card → 𝓏,sum_le_sum → 𝓐,insert_erase → 𝓒,sum_range_succ → 𝓖,eq_empty_iff_forall_notMem → 𝓚,mem_union_left → 𝓛,card_val → 𝓜,sum_union → 𝓡,card_singleton → 𝓥,filter_subset → 𝓧,add_sum_erase → 𝓨,card_union_add_card_inter → 𝓫,mul_sum → 𝓮,card_eq_zero → 𝓰,card_le_two → 𝓳,card_le_one → 𝓴,card_image_le → 𝓶,ne_of_mem_erase → 𝓺,mem_insert_self → 𝓻,filter_mem_eq_inter → 𝔀,card_le_univ → 𝔁,card_biUnion → 𝔂,card_powersetCard → 𝔄,card_range → 𝔅,inter_eq_right → 𝔆,inter_eq_left → 𝔉,mem_powerset → 𝔍,sum_le_sum_of_subset → 𝔎,mem_Ico → 𝔏,image_congr → 𝔐,image_subset_image → 𝔑,sum_subset → 𝔒,card_sdiff → 𝔓,pair_comm → 𝔖,mem_union_right → 𝔝,sum_comm → 𝔞,card_insert_le → 𝔣,val_injective → 𝔦,sum_erase_add → 𝔧,card_union_le → 𝔨,sum_sdiff → 𝔰,mem_sort → 𝔳,nonempty_iff_ne_empty → 𝔵,sum_multiset_count → 𝔾,card_erase_add_one → 𝔿,sum_sub_distrib → 𝕃,filter_congr → 𝕎,Icc → 𝕐,val_eq_zero → 𝕓,sum_ite_eq' → 𝕔,sum_val → 𝕡,sum_mul → 𝕢,sum_filter_add_sum_filter_not → 𝕶,subset_insert → 𝕷,sort_nodup → 𝕸,singleton_subset_iff → 𝕹,sdiff_subset → 𝕺,sdiff_nonempty → 𝕻,pairwise_sort → 𝕼,not_nonempty_iff_eq_empty → 𝕽,length_sort → 𝕾,induction → 𝕿,image_insert → 𝖀,filter_eq_empty_iff → 𝖁,exists_subset_card_eq → 𝖂,exists_ne_zero_of_sum_ne_zero → 𝖃,exists_max_image → 𝖄,erase_insert → 𝖅,empty_subset → 𝖆,disjoint_union_left → 𝖇,card_sdiff_add_card_eq_card → 𝖈,card_powerset → 𝖉,card_le_card_of_injOn → 𝖊,card_filter → 𝖋,card_eq_sum_ones → 𝖌,card → 𝖍,biUnion_subset_biUnion_of_subset_left → 𝖎,Ico → 𝖏
open Finset.Subset renaming refl → 𝓓,antisymm → 𝕮
open Fintype renaming card → 𝔚
open Function renaming iterate_succ_apply' → 𝓎,Injective → 𝓙,onFun → 𝔡,comp_def → 𝕵
open List renaming mem_toFinset → 𝓣,mem_map → 𝓷,not_mem_nil → 𝔈,mem_cons → 𝔕,all_eq_true → 𝔛,map_cons → 𝔫,sum_toFinset → 𝔯,length_map → 𝔷,range' → 𝕏,mem_cons_of_mem → 𝕒,length_zipWith → 𝕖,toFinset_cons → 𝕙,mem_cons_self → 𝕚,mem_range'_1 → 𝕞,nodup_cons → 𝕣,mem_append → 𝕤,replicate → 𝕦,zipWith → 𝕫,toFinset_card_of_nodup → 𝖕,sum_cons → 𝖖,pairwise_cons → 𝖗,nodup_nil → 𝖘,mem_flatMap → 𝖙,map_map → 𝖚,map_id' → 𝖛,map_congr_left → 𝖜,length_cons → 𝖝,eq_replicate_iff → 𝖞,dedup_sublist → 𝖟,dedup_eq_self → Ā,card_toFinset → ā
open List.Nodup renaming of_map → 𝕆,sublist → 𝕳
open Multiset renaming nodup_iff_count_le_one → 𝒹,count_eq_zero → 𝓔,mem_add → 𝓗,mem_toFinset → 𝓢,card_add → 𝓪,sum_add → 𝓭,replicate → 𝓱,sum_cons → 𝓵,mem_cons → 𝓾,mem_cons_of_mem → 𝔃,count_replicate_self → 𝔇,card_replicate → 𝔔,sum_replicate → 𝔗,mem_replicate → 𝔘,mem_cons_self → 𝔙,le_add_right → 𝔜,count → 𝔟,nodup_of_le → 𝔢,nodup_cons → 𝔥,count_add → 𝔩,toFinset_sum_count_eq → 𝔬,exists_mem_of_ne_zero → 𝔭,count_eq_one_of_mem → 𝔱,card_erase_of_mem → 𝔴,mem_of_mem_erase → 𝔶,count_singleton → 𝔹,insert_eq_cons → 𝔺,mem_singleton → 𝕀,notMem_zero → 𝕂,count_cons → 𝕄,cons_erase → 𝕅,count_pos → 𝕈,card_cons → 𝕉,card_pos → 𝕍,sum_zero → 𝕴
open Nat renaming choose → 𝓑,cast → 𝓩,mod_two_eq_zero_or_one → 𝓬,mul_succ → 𝓯,even_mul_pred_self → 𝓲,choose_two_right → 𝓸,mul_div_cancel' → 𝓹,add_sub_cancel → 𝓽,mod_eq_of_lt → 𝔊,add_le_add_right → 𝔌,cast_sum → 𝔤,pos_of_ne_zero → 𝔮,strong_induction_on → 𝕇,cast_mul → 𝕊,cast_add → 𝕌,eq_of_beq_eq_true → 𝕑,le_zero → 𝕕,pred_eq_sub_one → 𝕘,sub_add_cancel → 𝕜,div_mul_cancel → 𝕝,le_mul_self → 𝕥,add_le_add → 𝕨,le_of_dvd → 𝕩,cast_zero → 𝕪,cast_one → 𝕬
open Nat.ModEq renaming mul_left' → 𝕁
open Set renaming InjOn → 𝒼
open ZMod renaming natCast_zmod_val → 𝓘,val_injective → 𝓠,natCast_eq_zero_iff → 𝓦,castHom → 𝓼,natCast_eq_natCast_iff → 𝓿,val_lt → 𝔋,val_cast_of_lt → 𝔪,card → 𝔲,natCast_eq_natCast_iff' → 𝔸,natCast_self → 𝕛,val_natCast → 𝕟,val_eq_zero → 𝕠,val_zero → 𝕧,val → 𝕱,val_one_eq_one_mod → 𝖐,val_add → 𝖑,neg_eq_self_iff → 𝖒,natCast_mod → 𝖓,isUnit_iff_coprime → 𝖔

abbrev Fs := Finset
abbrev Zm := ZMod
abbrev Ms := Multiset
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1
open Finset Arxiv.«2607.08366»
open scoped Pointwise
def H1 : Prop :=
  ∀ N : ℕ, 92 ≤ N -> N < 124 -> N % 2 = 0 ->
    ∀ A : Fs (Zm N), #A = 7 -> 𝒼 (fun x => 2 * x) (A : Set (Zm N)) ->
      2 ≤ #(A.filter fun a => a.val % 2 = 0) -> 2 ≤ #(A.filter fun a => a.val % 2 = 1) ->
        ¬ IsValidMod A
def H2 : Prop :=
  ∀ N : ℕ, 184 ≤ N -> N < 248 -> N % 2 = 0 ->
    ∀ A : Fs (Zm N), #A = 8 -> 𝒼 (fun x => 2 * x) (A : Set (Zm N)) ->
      2 ≤ #(A.filter fun a => a.val % 2 = 0) -> 2 ≤ #(A.filter fun a => a.val % 2 = 1) ->
        ¬ IsValidMod A
def H3 : Prop :=
  ∀ A : Fs (Zm 120), #A = 7 -> (0 : Zm 120) ∈ A -> (60 : Zm 120) ∈ A -> ¬ IsValidMod A
section
lemma fn {N : ℕ} (ae : N % 2 = 1) :
    𝓙 (fun x : Zm N => (2 : Zm N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 ae)
  have hu : IsUnit (2 : Zm N) := (𝖔 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy
lemma ak {N : ℕ} (ae : N % 2 = 1) {x y : Zm N}
    (h : 2 * x = 2 * y) : x = y :=
  fn ae h
lemma add_self_cancel {N : ℕ} (ae : N % 2 = 1) {x y : Zm N}
    (h : x + x = y + y) : x = y :=
  ak ae (by linear_combination h)
lemma az {α : Type*} [AddCommMonoid α] (s : Fs α) :
    s.val.sum = ∑ x ∈ s, x := 𝕡 s
lemma af {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (P : Ms (Zm N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Fs (Zm N)) (hQ : Q ⊆ A)
    (dp : P.card = #Q) (bk : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : Zm N -> ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have js : ∑ x ∈ A, P.count x = P.card := by
    rw [← 𝔬 P]
    symm
    apply 𝔒
    · intro x hx
      exact hP x (𝓢.1 hx)
    · intro x _ hx
      exact 𝓔.2 (fun h => hx (𝓢.2 h))
  have mg : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← 𝓆, 𝔀, 𝔆.2 hQ]
    simp
  have dx : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine 𝒸 rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [𝒴, 𝒴, mg, js, 𝒵, smul_eq_mul, mul_one] at h1
    omega
  have ju : ∑ x ∈ A, (P.count x : Zm N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : Zm N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (𝔾 P).symm
    rw [← h1]
    symm
    apply 𝔒
    · intro x hx; exact hP x (𝓢.1 hx)
    · intro x _ hx
      rw [𝓔.2 (fun h => hx (𝓢.2 h))]
      simp
  have jt : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [𝒸 rfl this, ← 𝓆, 𝔀,
      𝔆.2 hQ]
  have fe : ∑ x ∈ A, (m x : Zm N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : Zm N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x =
        x + (P.count x : Zm N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : Zm N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N)) =
          1 + (P.count x : Zm N) := by
        have il := congrArg (𝓩 (R := Zm N)) hx
        simpa using il
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : Zm N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : Zm N) * x := by
      rw [← 𝒴, ← 𝒴]
      exact 𝒸 rfl h1
    rw [jt, ju, bk] at h2
    linear_combination h2
  have hm1 := hv m dx fe
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [𝔱 Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [𝓔.2 hxQ]
      omega
  · have h1 : P.count x = 0 := 𝓔.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := 𝓔.2 (fun h => hxA (hQ h))
    rw [h1, h2]
lemma bg {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {a b c d : Zm N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c /\ b = d) \/ (a = d /\ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Ms (Zm N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Fs (Zm N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have dp : ({a, b} : Ms (Zm N)).card = #({c, d} : Fs (Zm N)) := by
    rw [𝒲 hcd]; simp
  have bk : ({a, b} : Ms (Zm N)).sum = ∑ x ∈ ({c, d} : Fs (Zm N)), x := by
    rw [𝒪 hcd]; simp [heq]
  have bo := af hv {a, b} hP {c, d} hQ dp bk
  have adr : a ∈ ({c, d} : Fs (Zm N)).val := by
    rw [← bo]; simp
  have adq : b ∈ ({c, d} : Fs (Zm N)).val := by
    rw [← bo]; simp
  have hca : a = c \/ a = d := by simpa using adr
  have hcb : b = c \/ b = d := by simpa using adq
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩
lemma aj {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {a b c : Zm N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c /\ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := ak ae (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := bg hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab (by rw [← h1, ← h2])
lemma ah {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {a b c d : Zm N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c /\ b = d := by
  have bk : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    have h3 := aj ae hv ha hd hc (by linear_combination bk)
    exact absurd h3.1 hab
  · rcases bg hv ha hd hc hb hcb bk with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab
lemma ao {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {x y u v w : Zm N} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv' : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (heq : 2 * x + y = u + v + w) : False := by
  classical
  let P : Ms (Zm N) := {x, x, y}
  let Q : Fs (Zm N) := {u, v, w}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have em : #Q = 3 := by
    simp [Q, 𝒳, huv, huw, hvw]
  have fg : ∑ z ∈ Q, z = u + v + w := by
    simp [Q, 𝒾, huv, huw, hvw]; ring
  have ro : P.card = #Q := by rw [em]; simp [P]
  have iq : P.sum = ∑ z ∈ Q, z := by rw [fg]; simp [P]; linear_combination heq
  have bo := af hv P hP Q hQ ro iq
  have jy : P.count x = Q.val.count x := by rw [bo]
  have h1 : 2 ≤ P.count x := by
    simp [P]
  have h2 : Q.val.count x ≤ 1 := 𝒹.1 Q.nodup x
  omega
lemma ch {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {x a b c d : Zm N} (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : 4 * x = a + b + c + d) : False := by
  classical
  let P : Ms (Zm N) := {x, x, x, x}
  let Q : Fs (Zm N) := {a, b, c, d}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl; exact hx
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have em : #Q = 4 := by
    simp [Q, 𝒳, hab, hac, had, hbc, hbd, hcd]
  have fg : ∑ z ∈ Q, z = a + b + c + d := by
    simp [Q, 𝒾, hab, hac, had, hbc, hbd, hcd]; ring
  have ro : P.card = #Q := by rw [em]; simp [P]
  have iq : P.sum = ∑ z ∈ Q, z := by rw [fg]; simp [P]; linear_combination heq
  have bo := af hv P hP Q hQ ro iq
  have jy : P.count x = Q.val.count x := by rw [bo]
  have h1 : 4 ≤ P.count x := by simp [P]
  have h2 : Q.val.count x ≤ 1 := 𝒹.1 Q.nodup x
  omega
lemma bf {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) (k : ℕ) :
    𝒼 (fun S : Fs (Zm N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Fs (Zm N))) := by
  intro S hS T hT bk
  rw [𝒿, 𝒞] at hS hT
  have bo := af hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [𝓜, hS.2, hT.2]) (by simpa using bk)
  exact 𝔦 bo
lemma av {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [𝒷 (bf hv k), 𝔄]
lemma ai {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {d : Zm N} (hd0 : d ≠ 0)
    {P1 Q1 P2 Q2 : Fs (Zm N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hd1 : Disjoint P1 Q1) (hd2 : Disjoint P2 Q2)
    (hs1 : (∑ x ∈ Q1, x) - (∑ x ∈ P1, x) = d)
    (hs2 : (∑ x ∈ Q2, x) - (∑ x ∈ P2, x) = d)
    (hne : (P1, Q1) ≠ (P2, Q2)) :
    P1 ≠ P2 /\ Q1 ≠ Q2 /\ ¬ (P1 = Q2 /\ Q1 = P2) /\
    ¬ Disjoint P1 Q2 /\ ¬ Disjoint P2 Q1 /\
    (Disjoint P1 P2 \/ Disjoint Q1 Q2) := by
  classical
  rw [𝒞] at hP1 hQ1 hP2 hQ2
  have rr : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    have := bf hv 2 (𝒞.2 hQ1) (𝒞.2 hQ2) hq
    exact hne (Prod.ext rfl this)
  have aap : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    have := bf hv 2 (𝒞.2 hP1) (𝒞.2 hP2) hp
    exact hne (Prod.ext this rfl)
  have ade : ¬ (P1 = Q2 /\ Q1 = P2) := by
    rintro ⟨rfl, rfl⟩
    have : 2 * d = 0 := by linear_combination -(hs1 + hs2)
    exact hd0 (ak ae (by simpa using this))
  have kp : ¬ Disjoint P1 Q2 := by
    intro hdj
    have pw : P1 ∪ Q2 ⊆ A := 𝒽 hP1.1 hQ2.1
    have mv : (P2.val + Q1.val).card = #(P1 ∪ Q2) := by
      rw [𝒰 hdj, 𝓪, 𝓜, 𝓜,
        hP1.2, hQ1.2, hP2.2, hQ2.2]
    have mu : (P2.val + Q1.val).sum = ∑ x ∈ P1 ∪ Q2, x := by
      rw [𝓡 hdj, 𝓭, az, az]
      linear_combination hs1 - hs2
    have bo := af hv (P2.val + Q1.val)
      (fun x hx => by
        rw [𝓗] at hx
        rcases hx with hx | hx
        · exact hP2.1 hx
        · exact hQ1.1 hx)
      (P1 ∪ Q2) pw mv mu
    have be : P1 ⊆ P2 := by
      intro x hx
      have hx' : x ∈ P2.val + Q1.val := by
        rw [bo]; exact 𝓛 Q2 hx
      rw [𝓗] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx' (𝒠.1 hd1 hx)
    exact rr (𝒤 be (by rw [hP1.2, hP2.2]))
  have ko : ¬ Disjoint P2 Q1 := by
    intro hdj
    have pw : P2 ∪ Q1 ⊆ A := 𝒽 hP2.1 hQ1.1
    have mv : (P1.val + Q2.val).card = #(P2 ∪ Q1) := by
      rw [𝒰 hdj, 𝓪, 𝓜, 𝓜,
        hP1.2, hQ1.2, hP2.2, hQ2.2]
    have mu : (P1.val + Q2.val).sum = ∑ x ∈ P2 ∪ Q1, x := by
      rw [𝓡 hdj, 𝓭, az, az]
      linear_combination hs2 - hs1
    have bo := af hv (P1.val + Q2.val)
      (fun x hx => by
        rw [𝓗] at hx
        rcases hx with hx | hx
        · exact hP1.1 hx
        · exact hQ2.1 hx)
      (P2 ∪ Q1) pw mv mu
    have be : P2 ⊆ P1 := by
      intro x hx
      have hx' : x ∈ P1.val + Q2.val := by
        rw [bo]; exact 𝓛 Q1 hx
      rw [𝓗] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx' (𝒠.1 hd2 hx)
    exact rr (𝒤 be (by rw [hP2.2, hP1.2])).symm
  have oq : Disjoint P1 P2 \/ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases 𝒢.1 h.1 with ⟨a, ha1, ha2⟩
    rcases 𝒢.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hb1, hab⟩ : ∃ b ∈ P1, b ≠ a := by
      have : 1 < #P1 := by omega
      rcases 𝓉 this a with ⟨b, hb1, hab⟩
      exact ⟨b, hb1, hab⟩
    obtain ⟨c, hc2, hac⟩ : ∃ c ∈ P2, c ≠ a := by
      have : 1 < #P2 := by omega
      rcases 𝓉 this a with ⟨c, hc2, hac⟩
      exact ⟨c, hc2, hac⟩
    obtain ⟨v, hv1, huv⟩ : ∃ v ∈ Q1, v ≠ u := by
      have : 1 < #Q1 := by omega
      rcases 𝓉 this u with ⟨v, hv1, huv⟩
      exact ⟨v, hv1, huv⟩
    obtain ⟨w, hw2, huw⟩ : ∃ w ∈ Q2, w ≠ u := by
      have : 1 < #Q2 := by omega
      rcases 𝓉 this u with ⟨w, hw2, huw⟩
      exact ⟨w, hw2, huw⟩
    have ef : P1 = {a, b} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hab.symm, hP1.2]
    have ir : P2 = {a, c} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hac.symm, hP2.2]
    have db : Q1 = {u, v} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 huv.symm, hQ1.2]
    have ee : Q2 = {u, w} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 huw.symm, hQ2.2]
    have hbc : b ≠ c := by
      intro hbc; subst hbc; exact rr (by rw [ef, ir])
    have hbw : b = w := by
      rcases 𝒢.1 kp with ⟨x, hx1, hx2⟩
      rw [ef] at hx1; rw [ee] at hx2; simp at hx1 hx2
      rcases hx1 with rfl | rfl
      · exact absurd (by rw [ee]; simp [hx2]) (𝒠.1 hd2 ha2)
      · rcases hx2 with rfl | rfl
        · exact absurd hu1 (𝒠.1 hd1 hb1)
        · rfl
    have hcv : c = v := by
      rcases 𝒢.1 ko with ⟨x, hx2, hx1⟩
      rw [ir] at hx2; rw [db] at hx1; simp at hx1 hx2
      rcases hx2 with rfl | rfl
      · exact absurd (by rw [db]; simp [hx1]) (𝒠.1 hd1 ha1)
      · rcases hx1 with rfl | rfl
        · exact absurd hu2 (𝒠.1 hd2 hc2)
        · rfl
    rw [ef, db, 𝒪 hab.symm, 𝒪 huv.symm] at hs1
    rw [ir, ee, 𝒪 hac.symm, 𝒪 huw.symm] at hs2
    rw [← hcv] at hs1; rw [← hbw] at hs2
    have h2 : 2 * c = 2 * b := by linear_combination hs1 - hs2
    exact hbc (ak ae h2).symm
  exact ⟨rr, aap, ade, kp, ko, oq⟩
lemma ac {α : Type*} [DecidableEq α] {P : Fs α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a /\ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := 𝓉 (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply 𝒤
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [𝒲 hba.symm, hP]
lemma fa {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {d : Zm N} (hd0 : d ≠ 0)
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Fs (Zm N) × Fs (Zm N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    p1.1 ≠ p0.2 := by
  classical
  intro on
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
    h0.2.2.2 h1.2.2.2 hne01.symm
  have aaq : #p0.1 = 2 := (𝒞.1 h0.1).2
  have st : #p1.2 = 2 := (𝒞.1 h1.2.1).2
  rcases 𝒢.1 es.2.2.2.1 with ⟨a, haP0, haQ1⟩
  obtain ⟨b, hba, hP0eq⟩ := ac aaq haP0
  obtain ⟨z, hza, db⟩ := ac st haQ1
  have pu : b ∉ p1.2 := by
    intro pu
    have aan : p1.2 = p0.1 := by
      rw [hP0eq]
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hba.symm, st]
    exact es.2.2.1 ⟨aan.symm, on.symm⟩
  have aal : 2 ≤ #((S.erase p0).erase p1) := by
    have h1' : 3 ≤ #(S.erase p0) := by rw [𝒣 hp0]; omega
    have hp1' : p1 ∈ S.erase p0 := 𝒜.2 ⟨hne01, hp1⟩
    rw [𝒣 hp1']; omega
  obtain ⟨p2, hp2, p3, hp3, hne23⟩ := 𝒺.1 (by omega : 1 < #((S.erase p0).erase p1))
  have abc : ∀ p ∈ (S.erase p0).erase p1, b ∈ p.2 := by
    intro p hp
    have wj : p ≠ p1 := (𝒜.1 hp).1
    have wk : p ≠ p0 := (𝒜.1 (𝒜.1 hp).2).1
    have hpS : p ∈ S := (𝒜.1 (𝒜.1 hp).2).2
    have hgp := hS p hpS
    have ms := ai ae hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 wk.symm
    have lm := ai ae hv hd0 h1.1 h1.2.1 hgp.1 hgp.2.1 h1.2.2.1 hgp.2.2.1
      h1.2.2.2 hgp.2.2.2 wj.symm
    have hnd1p : ¬ Disjoint p1.1 p.1 := by
      rw [on]; exact fun hd => ms.2.2.2.2.1 hd.symm
    have ev : Disjoint p1.2 p.2 := lm.2.2.2.2.2.resolve_left hnd1p
    have ka : a ∉ p.2 := 𝒠.1 ev haQ1
    rcases 𝒢.1 ms.2.2.2.1 with ⟨x, hxP0, hxQ⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxQ ka
    · exact hxQ
  have hb2 : b ∈ p2.2 := abc p2 hp2
  have hb3 : b ∈ p3.2 := abc p3 hp3
  have ft : p2 ∈ S := (𝒜.1 (𝒜.1 hp2).2).2
  have jx : p3 ∈ S := (𝒜.1 (𝒜.1 hp3).2).2
  have adi : p2 ≠ p0 := (𝒜.1 (𝒜.1 hp2).2).1
  have adg : p3 ≠ p0 := (𝒜.1 (𝒜.1 hp3).2).1
  have adh : p2 ≠ p1 := (𝒜.1 hp2).1
  have adf : p3 ≠ p1 := (𝒜.1 hp3).1
  have h2 := hS p2 ft
  have h3 := hS p3 jx
  have ik := ai ae hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
    h2.2.2.2 h3.2.2.2 hne23
  have aei : Disjoint p2.1 p3.1 :=
    ik.2.2.2.2.2.resolve_right (𝒢.2 ⟨b, hb2, hb3⟩)
  have er := ai ae hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    h1.2.2.2 h2.2.2.2 adh.symm
  have ln := ai ae hv hd0 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
    h1.2.2.2 h3.2.2.2 adf.symm
  have tz : a ∈ p2.1 \/ a ∈ p3.1 := by
    rcases 𝒢.1 er.2.2.2.2.1 with ⟨x, hxP2, hxQ1⟩
    rcases 𝒢.1 ln.2.2.2.2.1 with ⟨y, hyP3, hyQ1⟩
    rw [db] at hxQ1 hyQ1; simp at hxQ1 hyQ1
    rcases hxQ1 with rfl | rfl
    · exact Or.inl hxP2
    · rcases hyQ1 with rfl | rfl
      · exact Or.inr hyP3
      · exact absurd hyP3 (𝒠.1 aei hxP2)
  rcases tz with ha2 | ha3
  · have gf := ai ae hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
      h0.2.2.2 h2.2.2.2 adi.symm
    have wy : Disjoint p0.2 p2.2 :=
      gf.2.2.2.2.2.resolve_left (𝒢.2 ⟨a, haP0, ha2⟩)
    rw [← on] at wy
    exact er.2.2.2.1 wy
  · have xe := ai ae hv hd0 h0.1 h0.2.1 h3.1 h3.2.1 h0.2.2.1 h3.2.2.1
      h0.2.2.2 h3.2.2.2 adg.symm
    have wx : Disjoint p0.2 p3.2 :=
      xe.2.2.2.2.2.resolve_left (𝒢.2 ⟨a, haP0, ha3⟩)
    rw [← on] at wx
    exact ln.2.2.2.1 wx
lemma jh {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {d : Zm N} (hd0 : d ≠ 0)
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Fs (Zm N) × Fs (Zm N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    p1.2 ≠ p0.1 := by
  classical
  let Sw := S.image Prod.swap
  have hSw : ∀ p ∈ Sw, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = -d := by
    intro p hp
    rcases 𝒡.1 hp with ⟨⟨P, Q⟩, hq, rfl⟩
    have h := hS (P, Q) hq
    exact ⟨h.2.1, h.1, h.2.2.1.symm, by dsimp [Prod.swap]; linear_combination -h.2.2.2⟩
  have hSw4 : 4 ≤ #Sw := by
    rw [𝒩 S Prod.swap_injective]; exact h4
  have hne : Prod.swap p1 ≠ Prod.swap p0 := fun h => hne01 (Prod.swap_injective h)
  exact fa ae hv (neg_ne_zero.2 hd0) Sw hSw hSw4
    (𝓀 _ hp0) (𝓀 _ hp1) hne
lemma nj {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {d : Zm N} (hd0 : d ≠ 0)
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Fs (Zm N) × Fs (Zm N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    ¬ (Disjoint p1.1 p0.1 /\ Disjoint p1.2 p0.2) := by
  classical
  rintro ⟨ge, ev⟩
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
    h0.2.2.2 h1.2.2.2 hne01.symm
  have ye : #p0.1 = 2 := (𝒞.1 h0.1).2
  have ya : #p0.2 = 2 := (𝒞.1 h0.2.1).2
  have rq : #p1.1 = 2 := (𝒞.1 h1.1).2
  have aao : #p1.2 = 2 := (𝒞.1 h1.2.1).2
  rcases 𝒢.1 es.2.2.2.2.1 with ⟨c, hcP1, hcQ0⟩
  rcases 𝒢.1 es.2.2.2.1 with ⟨a, haP0, haQ1⟩
  obtain ⟨e, hec, hQ0eq⟩ := ac ya hcQ0
  obtain ⟨b, hba, hP0eq⟩ := ac ye haP0
  obtain ⟨w, hwc, ef⟩ := ac rq hcP1
  obtain ⟨z, hza, db⟩ := ac aao haQ1
  have tk : e ∉ p1.1 := by
    intro he
    have hEq : p1.1 = p0.2 := by
      rw [hQ0eq]; symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hec.symm, rq]
    exact fa ae hv hd0 S hS h4 hp0 hp1 hne01 hEq
  have tr : b ∉ p1.2 := by
    intro hb
    have hEq : p1.2 = p0.1 := by
      rw [hP0eq]; symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hba.symm, aao]
    exact jh ae hv hd0 S hS h4 hp0 hp1 hne01 hEq
  have hwb : w ≠ b := by
    intro h; subst h
    have hwP1 : w ∈ p1.1 := by rw [ef]; simp
    have hwP0 : w ∈ p0.1 := by rw [hP0eq]; simp
    exact 𝒠.1 ge hwP1 hwP0
  have hze : z ≠ e := by
    intro h; subst h
    have hzQ1 : z ∈ p1.2 := by rw [db]; simp
    have hzQ0 : z ∈ p0.2 := by rw [hQ0eq]; simp
    exact 𝒠.1 ev hzQ1 hzQ0
  have nv : e ≠ b /\ e ≠ w := by
    constructor
    · intro h; subst h
      have : e ∈ p0.1 := by rw [hP0eq]; simp
      exact 𝒠.1 h0.2.2.1 this (by rw [hQ0eq]; simp)
    · intro h; subst h; exact tk (by rw [ef]; simp)
  have no : z ≠ b /\ z ≠ w := by
    constructor
    · intro h; subst h; exact tr (by rw [db]; simp)
    · intro h; subst h
      have hzP1 : z ∈ p1.1 := by rw [ef]; simp
      exact 𝒠.1 h1.2.2.1 hzP1 (by rw [db]; simp)
  have nx : Disjoint ({e, z} : Fs (Zm N)) ({b, w} : Fs (Zm N)) := by
    rw [𝒠]
    intro x hx hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact nv.1 rfl
    · exact nv.2 rfl
    · exact no.1 rfl
    · exact no.2 rfl
  have aal : 2 ≤ #((S.erase p0).erase p1) := by
    have h1' : 3 ≤ #(S.erase p0) := by rw [𝒣 hp0]; omega
    have hp1' : p1 ∈ S.erase p0 := 𝒜.2 ⟨hne01, hp1⟩
    rw [𝒣 hp1']; omega
  obtain ⟨p2, hp2, p3, hp3, hne23⟩ := 𝒺.1 (by omega : 1 < #((S.erase p0).erase p1))
  have od : ∀ p ∈ (S.erase p0).erase p1, p.2 = {b, w} \/ p.1 = {e, z} := by
    intro p hp
    have wj : p ≠ p1 := (𝒜.1 hp).1
    have wk : p ≠ p0 := (𝒜.1 (𝒜.1 hp).2).1
    have hpS : p ∈ S := (𝒜.1 (𝒜.1 hp).2).2
    have hgp := hS p hpS
    have hPc : #p.1 = 2 := (𝒞.1 hgp.1).2
    have hQc : #p.2 = 2 := (𝒞.1 hgp.2.1).2
    have ms := ai ae hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 wk.symm
    have lm := ai ae hv hd0 h1.1 h1.2.1 hgp.1 hgp.2.1 h1.2.2.1 hgp.2.2.1
      h1.2.2.2 hgp.2.2.2 wj.symm
    by_cases hcP : c ∈ p.1
    · left
      have aeg : Disjoint p1.2 p.2 :=
        lm.2.2.2.2.2.resolve_left (𝒢.2 ⟨c, hcP1, hcP⟩)
      have ka : a ∉ p.2 := 𝒠.1 aeg haQ1
      have rg : c ∉ p.2 := 𝒠.1 hgp.2.2.1 hcP
      have hbQ : b ∈ p.2 := by
        rcases 𝒢.1 ms.2.2.2.1 with ⟨x, hxP0, hxQ⟩
        rw [hP0eq] at hxP0; simp at hxP0
        rcases hxP0 with rfl | rfl
        · exact absurd hxQ ka
        · exact hxQ
      have hwQ : w ∈ p.2 := by
        rcases 𝒢.1 lm.2.2.2.1 with ⟨x, hxP1, hxQ⟩
        rw [ef] at hxP1; simp at hxP1
        rcases hxP1 with rfl | rfl
        · exact absurd hxQ rg
        · exact hxQ
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hwb.symm, hQc]
    · by_cases haP : a ∈ p.1
      · left
        have aeh : Disjoint p0.2 p.2 :=
          ms.2.2.2.2.2.resolve_left (𝒢.2 ⟨a, haP0, haP⟩)
        have rg : c ∉ p.2 := 𝒠.1 aeh hcQ0
        have ka : a ∉ p.2 := 𝒠.1 hgp.2.2.1 haP
        have hbQ : b ∈ p.2 := by
          rcases 𝒢.1 ms.2.2.2.1 with ⟨x, hxP0, hxQ⟩
          rw [hP0eq] at hxP0; simp at hxP0
          rcases hxP0 with rfl | rfl
          · exact absurd hxQ ka
          · exact hxQ
        have hwQ : w ∈ p.2 := by
          rcases 𝒢.1 lm.2.2.2.1 with ⟨x, hxP1, hxQ⟩
          rw [ef] at hxP1; simp at hxP1
          rcases hxP1 with rfl | rfl
          · exact absurd hxQ rg
          · exact hxQ
        symm; apply 𝒤
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [𝒲 hwb.symm, hQc]
      · right
        have heP : e ∈ p.1 := by
          rcases 𝒢.1 ms.2.2.2.2.1 with ⟨x, hxP, hxQ0⟩
          rw [hQ0eq] at hxQ0; simp at hxQ0
          rcases hxQ0 with rfl | rfl
          · exact absurd hxP hcP
          · exact hxP
        have hzP : z ∈ p.1 := by
          rcases 𝒢.1 lm.2.2.2.2.1 with ⟨x, hxP, hxQ1⟩
          rw [db] at hxQ1; simp at hxQ1
          rcases hxQ1 with rfl | rfl
          · exact absurd hxP haP
          · exact hxP
        symm; apply 𝒤
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [𝒲 hze.symm, hPc]
  have ft : p2 ∈ S := (𝒜.1 (𝒜.1 hp2).2).2
  have jx : p3 ∈ S := (𝒜.1 (𝒜.1 hp3).2).2
  have h2 := hS p2 ft
  have h3 := hS p3 jx
  have ik := ai ae hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
    h2.2.2.2 h3.2.2.2 hne23
  rcases od p2 hp2 with h2Q | h2P <;> rcases od p3 hp3 with h3Q | h3P
  · exact ik.2.1 (by rw [h2Q, h3Q])
  · exact ik.2.2.2.2.1 (by rw [h3P, h2Q]; exact nx)
  · exact ik.2.2.2.1 (by rw [h2P, h3Q]; exact nx)
  · exact ik.1 (by rw [h2P, h3P])
lemma ed {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {d : Zm N} (hd0 : d ≠ 0)
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    {p0 p1 p2 p3 : Fs (Zm N) × Fs (Zm N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (h01 : p1 ≠ p0) (h02 : p2 ≠ p0) (h03 : p3 ≠ p0)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1A : ¬ Disjoint p1.1 p0.1 /\ Disjoint p1.2 p0.2)
    (h2A : ¬ Disjoint p2.1 p0.1 /\ Disjoint p2.2 p0.2)
    (h3B : Disjoint p3.1 p0.1 /\ ¬ Disjoint p3.2 p0.2) : False := by
  classical
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have h2 := hS p2 hp2
  have h3 := hS p3 hp3
  have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1 h0.2.2.2 h1.2.2.2 h01.symm
  have gf := ai ae hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1 h0.2.2.2 h2.2.2.2 h02.symm
  have xe := ai ae hv hd0 h0.1 h0.2.1 h3.1 h3.2.1 h0.2.2.1 h3.2.2.1 h0.2.2.2 h3.2.2.2 h03.symm
  have er := ai ae hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2 h12
  have ln := ai ae hv hd0 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1 h1.2.2.2 h3.2.2.2 h13
  have ik := ai ae hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1 h2.2.2.2 h3.2.2.2 h23
  have ye : #p0.1 = 2 := (𝒞.1 h0.1).2
  have ya : #p0.2 = 2 := (𝒞.1 h0.2.1).2
  have rq : #p1.1 = 2 := (𝒞.1 h1.1).2
  have aao : #p1.2 = 2 := (𝒞.1 h1.2.1).2
  have hP2c : #p2.1 = 2 := (𝒞.1 h2.1).2
  have hQ2c : #p2.2 = 2 := (𝒞.1 h2.2.1).2
  have hP3c : #p3.1 = 2 := (𝒞.1 h3.1).2
  have hQ3c : #p3.2 = 2 := (𝒞.1 h3.2.1).2
  rcases 𝒢.1 h1A.1 with ⟨a, haP1, haP0⟩
  obtain ⟨b, hba, hP0eq⟩ := ac ye haP0
  have zz : b ∈ p0.1 := by rw [hP0eq]; simp
  have tw : a ∉ p1.2 := 𝒠.1 h1.2.2.1 haP1
  have pu : b ∈ p1.2 := by
    rcases 𝒢.1 es.2.2.2.1 with ⟨x, hxP0, hxQ1⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxQ1 tw
    · exact hxQ1
  have ty : a ∉ p2.1 := by
    intro haP2
    have tv : a ∉ p2.2 := 𝒠.1 h2.2.2.1 haP2
    have hbQ2 : b ∈ p2.2 := by
      rcases 𝒢.1 gf.2.2.2.1 with ⟨x, hxP0, hxQ2⟩
      rw [hP0eq] at hxP0; simp at hxP0
      rcases hxP0 with rfl | rfl
      · exact absurd hxQ2 tv
      · exact hxQ2
    rcases er.2.2.2.2.2 with ge | ev
    · exact 𝒠.1 ge haP1 haP2
    · exact 𝒠.1 ev pu hbQ2
  have hbP2 : b ∈ p2.1 := by
    rcases 𝒢.1 h2A.1 with ⟨x, hxP2, hxP0⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxP2 ty
    · exact hxP2
  have tn : b ∉ p2.2 := 𝒠.1 h2.2.2.1 hbP2
  have haQ2 : a ∈ p2.2 := by
    rcases 𝒢.1 gf.2.2.2.1 with ⟨x, hxP0, hxQ2⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact hxQ2
    · exact absurd hxQ2 tn
  rcases 𝒢.1 es.2.2.2.2.1 with ⟨c, hcP1, hcQ0⟩
  obtain ⟨e, hec, hQ0eq⟩ := ac ya hcQ0
  have zs : e ∈ p0.2 := by rw [hQ0eq]; simp
  obtain ⟨w1, hw1b, db⟩ := ac aao pu
  obtain ⟨w2, hw2a, ee⟩ := ac hQ2c haQ2
  have pf : w1 ∈ p1.2 := by rw [db]; simp
  have abd : w2 ∈ p2.2 := by rw [ee]; simp
  have tx : a ∉ p3.1 := 𝓊.1 h3B.1 haP0
  have ts : b ∉ p3.1 := 𝓊.1 h3B.1 zz
  have hw1P3 : w1 ∈ p3.1 := by
    rcases 𝒢.1 ln.2.2.2.2.1 with ⟨x, hxP3, hxQ1⟩
    rw [db] at hxQ1; simp at hxQ1
    rcases hxQ1 with rfl | rfl
    · exact absurd hxP3 ts
    · exact hxP3
  have hw2P3 : w2 ∈ p3.1 := by
    rcases 𝒢.1 ik.2.2.2.2.1 with ⟨x, hxP3, hxQ2⟩
    rw [ee] at hxQ2; simp at hxQ2
    rcases hxQ2 with rfl | rfl
    · exact absurd hxP3 tx
    · exact hxP3
  rcases 𝒢.1 xe.2.2.2.2.1 with ⟨x0, hx0P3, hx0Q0⟩
  have tf : w1 ≠ x0 := fun h => by subst h; exact 𝒠.1 h1A.2 pf hx0Q0
  have te : w2 ≠ x0 := fun h => by subst h; exact 𝒠.1 h2A.2 abd hx0Q0
  have hw_eq : w1 = w2 := by
    obtain ⟨y, hyx0, ob'⟩ := ac hP3c hx0P3
    have h1y : w1 = y := by
      have : w1 ∈ ({x0, y} : Fs (Zm N)) := by rw [← ob']; exact hw1P3
      simp at this; exact this.resolve_left tf
    have h2y : w2 = y := by
      have : w2 ∈ ({x0, y} : Fs (Zm N)) := by rw [← ob']; exact hw2P3
      simp at this; exact this.resolve_left te
    rw [h1y, h2y]
  subst hw_eq
  have aej : Disjoint p1.1 p2.1 :=
    er.2.2.2.2.2.resolve_right (𝒢.2 ⟨w1, pf, abd⟩)
  have hac : a ≠ c := fun h => by subst h; exact 𝒠.1 h0.2.2.1 haP0 hcQ0
  have hae : a ≠ e := fun h => by subst h; exact 𝒠.1 h0.2.2.1 haP0 zs
  have hbc : b ≠ c := fun h => by subst h; exact 𝒠.1 h0.2.2.1 zz hcQ0
  have hbe : b ≠ e := fun h => by subst h; exact 𝒠.1 h0.2.2.1 zz zs
  have zx : c ≠ w1 := fun h => by subst h; exact 𝒠.1 h1A.2 pf hcQ0
  have zr : e ≠ w1 := fun h => by subst h; exact 𝒠.1 h1A.2 pf zs
  have ef : p1.1 = {a, c} := by
    symm; apply 𝒤
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [𝒲 hac, rq]
  have tm : c ∉ p2.1 := 𝒠.1 aej hcP1
  have heP2 : e ∈ p2.1 := by
    rcases 𝒢.1 gf.2.2.2.2.1 with ⟨x, hxP2, hxQ0⟩
    rw [hQ0eq] at hxQ0; simp at hxQ0
    rcases hxQ0 with rfl | rfl
    · exact absurd hxP2 tm
    · exact hxP2
  have ir : p2.1 = {b, e} := by
    symm; apply 𝒤
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [𝒲 hbe, hP2c]
  have haA : a ∈ A := (𝒞.1 h0.1).1 haP0
  have hbA : b ∈ A := (𝒞.1 h0.1).1 zz
  have hcA : c ∈ A := (𝒞.1 h0.2.1).1 hcQ0
  have heA : e ∈ A := (𝒞.1 h0.2.1).1 zs
  have hwA : w1 ∈ A := (𝒞.1 h1.2.1).1 pf
  have hs0 : (c + e) - (a + b) = d := by
    have := h0.2.2.2; rw [hP0eq, hQ0eq, 𝒪 hba.symm, 𝒪 hec.symm] at this; exact this
  have hs1 : (b + w1) - (a + c) = d := by
    have := h1.2.2.2; rw [ef, db, 𝒪 hac, 𝒪 hw1b.symm] at this; exact this
  have hs2 : (a + w1) - (b + e) = d := by
    have := h2.2.2.2; rw [ir, ee, 𝒪 hbe, 𝒪 hw2a.symm] at this; exact this
  rw [hQ0eq] at hx0Q0; simp at hx0Q0
  rcases hx0Q0 with hx0c | hx0e
  ·
    have hcP3 : c ∈ p3.1 := hx0c ▸ hx0P3
    have ob : p3.1 = {c, w1} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 zx, hP3c]
    have ny : c ∉ p3.2 := 𝒠.1 h3.2.2.1 hcP3
    have heQ3 : e ∈ p3.2 := by
      rcases 𝒢.1 h3B.2 with ⟨x, hxQ3, hxQ0⟩
      rw [hQ0eq] at hxQ0; simp at hxQ0
      rcases hxQ0 with rfl | rfl
      · exact absurd hxQ3 ny
      · exact hxQ3
    have haQ3 : a ∈ p3.2 := by
      rcases 𝒢.1 ln.2.2.2.1 with ⟨x, hxP1, hxQ3⟩
      rw [ef] at hxP1; simp at hxP1
      rcases hxP1 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 ny
    have xz : p3.2 = {a, e} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hae, hQ3c]
    have hs3 : (a + e) - (c + w1) = d := by
      have := h3.2.2.2; rw [ob, xz, 𝒪 zx, 𝒪 hae] at this; exact this
    exact ch hv haA hbA hcA heA hwA
      hbc hbe hw1b.symm hec.symm zx zr (by linear_combination -hs0 - hs1 + hs2 + hs3)
  ·
    have heP3 : e ∈ p3.1 := hx0e ▸ hx0P3
    have ob : p3.1 = {e, w1} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 zr, hP3c]
    have nw : e ∉ p3.2 := 𝒠.1 h3.2.2.1 heP3
    have hcQ3 : c ∈ p3.2 := by
      rcases 𝒢.1 h3B.2 with ⟨x, hxQ3, hxQ0⟩
      rw [hQ0eq] at hxQ0; simp at hxQ0
      rcases hxQ0 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 nw
    have hbQ3 : b ∈ p3.2 := by
      rcases 𝒢.1 ik.2.2.2.1 with ⟨x, hxP2, hxQ3⟩
      rw [ir] at hxP2; simp at hxP2
      rcases hxP2 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 nw
    have xz : p3.2 = {b, c} := by
      symm; apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 hbc, hQ3c]
    have hs3 : (b + c) - (e + w1) = d := by
      have := h3.2.2.2; rw [ob, xz, 𝒪 zr, 𝒪 hbc] at this; exact this
    exact ch hv hbA haA hcA heA hwA
      hac hae hw2a.symm hec.symm zx zr (by linear_combination -hs0 + hs1 - hs2 + hs3)
lemma lq {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {d : Zm N} (hd0 : d ≠ 0)
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d) :
    #S ≤ 3 := by
  classical
  by_contra hlt
  have h4 : 4 ≤ #S := by omega
  obtain ⟨p0, hp0⟩ := 𝒧.1 (by omega : 0 < #S)
  have h0 := hS p0 hp0
  let S' := S.erase p0
  have hS'card : 3 ≤ #S' := by rw [𝒣 hp0]; omega
  let SA := S'.filter (fun p => ¬ Disjoint p.1 p0.1)
  let SB := S'.filter (fun p => Disjoint p.1 p0.1)
  have hAB : #SA + #SB = #S' := by
    have h := 𝒶 (s := S') (fun p => ¬ Disjoint p.1 p0.1)
    have e : (S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = SB := 𝕎 (fun _ _ => not_not)
    rw [e] at h; exact h
  have di : ∀ p ∈ SA, ¬ Disjoint p.1 p0.1 /\ Disjoint p.2 p0.2 := by
    intro p hp
    have hpS' := (𝒝.1 hp).1
    have hnd := (𝒝.1 hp).2
    have hne : p ≠ p0 := (𝒜.1 hpS').1
    have hpS : p ∈ S := (𝒜.1 hpS').2
    have hgp := hS p hpS
    have hci := ai ae hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hne.symm
    exact ⟨hnd, (hci.2.2.2.2.2.resolve_left (fun h => hnd h.symm)).symm⟩
  have cw : ∀ p ∈ SB, Disjoint p.1 p0.1 /\ ¬ Disjoint p.2 p0.2 := by
    intro p hp
    have hpS' := (𝒝.1 hp).1
    have hdj := (𝒝.1 hp).2
    have hne : p ≠ p0 := (𝒜.1 hpS').1
    have hpS : p ∈ S := (𝒜.1 hpS').2
    exact ⟨hdj, fun ev => nj ae hv hd0 S hS h4 hp0 hpS hne ⟨hdj, ev⟩⟩
  have aag : #SA ≤ 2 := by
    have ye : #p0.1 = 2 := (𝒞.1 h0.1).2
    have hneP0 : p0.1.Nonempty := 𝒧.1 (by omega)
    obtain ⟨a, haP0⟩ := hneP0
    obtain ⟨b, hba, hP0eq⟩ := ac ye haP0
    let SAa := SA.filter (fun p => a ∈ p.1)
    let SAb := SA.filter (fun p => a ∉ p.1)
    have fs : #SAa + #SAb = #SA := 𝒶 _
    have hSAa_le1 : #SAa ≤ 1 := by
      by_contra h
      obtain ⟨p1, hp1, p2, hp2, hne12⟩ := 𝒺.1 (by omega : 1 < #SAa)
      have ha1 : a ∈ p1.1 := (𝒝.1 hp1).2
      have ha2 : a ∈ p2.1 := (𝒝.1 hp2).2
      have ie' := (𝒝.1 (𝒝.1 hp1).1).1
      have ft' := (𝒝.1 (𝒝.1 hp2).1).1
      have h1 := hS p1 (𝒜.1 ie').2
      have h2 := hS p2 (𝒜.1 ft').2
      have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
        h0.2.2.2 h1.2.2.2 (𝒜.1 ie').1.symm
      have gf := ai ae hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
        h0.2.2.2 h2.2.2.2 (𝒜.1 ft').1.symm
      have er := ai ae hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2 h2.2.2.2 hne12
      have hb1 : b ∈ p1.2 := by
        rcases 𝒢.1 es.2.2.2.1 with ⟨x, hx0, hx1⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx1 (𝒠.1 h1.2.2.1 ha1)
        · exact hx1
      have hb2 : b ∈ p2.2 := by
        rcases 𝒢.1 gf.2.2.2.1 with ⟨x, hx0, hx2⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx2 (𝒠.1 h2.2.2.1 ha2)
        · exact hx2
      rcases er.2.2.2.2.2 with ge | ev
      · exact 𝒠.1 ge ha1 ha2
      · exact 𝒠.1 ev hb1 hb2
    have hSAb_le1 : #SAb ≤ 1 := by
      by_contra h
      obtain ⟨p1, hp1, p2, hp2, hne12⟩ := 𝒺.1 (by omega : 1 < #SAb)
      have ha1 : a ∉ p1.1 := (𝒝.1 hp1).2
      have ha2 : a ∉ p2.1 := (𝒝.1 hp2).2
      have abl := (𝒝.1 hp1).1
      have abj := (𝒝.1 hp2).1
      have hb1P : b ∈ p1.1 := by
        rcases 𝒢.1 (di p1 abl).1 with ⟨x, hx1, hx0⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx1 ha1
        · exact hx1
      have hb2P : b ∈ p2.1 := by
        rcases 𝒢.1 (di p2 abj).1 with ⟨x, hx2, hx0⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx2 ha2
        · exact hx2
      have ie' := (𝒝.1 abl).1
      have ft' := (𝒝.1 abj).1
      have h1 := hS p1 (𝒜.1 ie').2
      have h2 := hS p2 (𝒜.1 ft').2
      have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
        h0.2.2.2 h1.2.2.2 (𝒜.1 ie').1.symm
      have gf := ai ae hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
        h0.2.2.2 h2.2.2.2 (𝒜.1 ft').1.symm
      have er := ai ae hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2 h2.2.2.2 hne12
      have ha1Q : a ∈ p1.2 := by
        rcases 𝒢.1 es.2.2.2.1 with ⟨x, hx0, hx1⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact hx1
        · exact absurd hx1 (𝒠.1 h1.2.2.1 hb1P)
      have ha2Q : a ∈ p2.2 := by
        rcases 𝒢.1 gf.2.2.2.1 with ⟨x, hx0, hx2⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact hx2
        · exact absurd hx2 (𝒠.1 h2.2.2.1 hb2P)
      rcases er.2.2.2.2.2 with ge | ev
      · exact 𝒠.1 ge hb1P hb2P
      · exact 𝒠.1 ev ha1Q ha2Q
    omega
  by_cases hA2 : 2 ≤ #SA
  · have hB1 : 1 ≤ #SB := by omega
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := 𝒺.1 (by omega : 1 < #SA)
    obtain ⟨p3, hp3⟩ := 𝒧.1 (by omega : 0 < #SB)
    have ie' := (𝒝.1 hp1).1
    have ft' := (𝒝.1 hp2).1
    have jx' := (𝒝.1 hp3).1
    have h13 : p1 ≠ p3 := fun h => by
      subst h; exact (di p1 hp1).1 (cw p1 hp3).1
    have h23 : p2 ≠ p3 := fun h => by
      subst h; exact (di p2 hp2).1 (cw p2 hp3).1
    exact ed ae hv hd0 S hS hp0
      (𝒜.1 ie').2 (𝒜.1 ft').2 (𝒜.1 jx').2
      (𝒜.1 ie').1 (𝒜.1 ft').1 (𝒜.1 jx').1
      hne12 h13 h23 (di p1 hp1) (di p2 hp2) (cw p3 hp3)
  ·
    have aae : #SB ≤ 2 := by
      have ya : #p0.2 = 2 := (𝒞.1 h0.2.1).2
      obtain ⟨c, hcQ0⟩ := 𝒧.1 (by omega : 0 < #p0.2)
      obtain ⟨e, hec, hQ0eq⟩ := ac ya hcQ0
      let SBc := SB.filter (fun p => c ∈ p.2)
      let SBe := SB.filter (fun p => c ∉ p.2)
      have fs : #SBc + #SBe = #SB := 𝒶 _
      have hSBc_le1 : #SBc ≤ 1 := by
        by_contra h
        obtain ⟨p1, hp1, p2, hp2, hne12⟩ := 𝒺.1 (by omega : 1 < #SBc)
        have hc1 : c ∈ p1.2 := (𝒝.1 hp1).2
        have hc2 : c ∈ p2.2 := (𝒝.1 hp2).2
        have ie' := (𝒝.1 (𝒝.1 hp1).1).1
        have ft' := (𝒝.1 (𝒝.1 hp2).1).1
        have h1 := hS p1 (𝒜.1 ie').2
        have h2 := hS p2 (𝒜.1 ft').2
        have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
          h0.2.2.2 h1.2.2.2 (𝒜.1 ie').1.symm
        have gf := ai ae hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
          h0.2.2.2 h2.2.2.2 (𝒜.1 ft').1.symm
        have er := ai ae hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2 h2.2.2.2 hne12
        have he1 : e ∈ p1.1 := by
          rcases 𝒢.1 es.2.2.2.2.1 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 (𝓊.1 h1.2.2.1 hc1)
          · exact hx1
        have he2 : e ∈ p2.1 := by
          rcases 𝒢.1 gf.2.2.2.2.1 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx2 (𝓊.1 h2.2.2.1 hc2)
          · exact hx2
        rcases er.2.2.2.2.2 with ge | ev
        · exact 𝒠.1 ge he1 he2
        · exact 𝒠.1 ev hc1 hc2
      have hSBe_le1 : #SBe ≤ 1 := by
        by_contra h
        obtain ⟨p1, hp1, p2, hp2, hne12⟩ := 𝒺.1 (by omega : 1 < #SBe)
        have hc1 : c ∉ p1.2 := (𝒝.1 hp1).2
        have hc2 : c ∉ p2.2 := (𝒝.1 hp2).2
        have abk := (𝒝.1 hp1).1
        have abi := (𝒝.1 hp2).1
        have he1Q : e ∈ p1.2 := by
          rcases 𝒢.1 (cw p1 abk).2 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 hc1
          · exact hx1
        have he2Q : e ∈ p2.2 := by
          rcases 𝒢.1 (cw p2 abi).2 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx2 hc2
          · exact hx2
        have ie' := (𝒝.1 abk).1
        have ft' := (𝒝.1 abi).1
        have h1 := hS p1 (𝒜.1 ie').2
        have h2 := hS p2 (𝒜.1 ft').2
        have es := ai ae hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
          h0.2.2.2 h1.2.2.2 (𝒜.1 ie').1.symm
        have gf := ai ae hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
          h0.2.2.2 h2.2.2.2 (𝒜.1 ft').1.symm
        have er := ai ae hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2 h2.2.2.2 hne12
        have hc1P : c ∈ p1.1 := by
          rcases 𝒢.1 es.2.2.2.2.1 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact hx1
          · exact absurd hx1 (𝓊.1 h1.2.2.1 he1Q)
        have hc2P : c ∈ p2.1 := by
          rcases 𝒢.1 gf.2.2.2.2.1 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact hx2
          · exact absurd hx2 (𝓊.1 h2.2.2.1 he2Q)
        rcases er.2.2.2.2.2 with ge | ev
        · exact 𝒠.1 ge hc1P hc2P
        · exact 𝒠.1 ev he1Q he2Q
      omega
    have hB2 : 2 ≤ #SB := by omega
    have hA1 : 1 ≤ #SA := by omega
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := 𝒺.1 (by omega : 1 < #SB)
    obtain ⟨p3, hp3⟩ := 𝒧.1 (by omega : 0 < #SA)
    have ie' := (𝒝.1 hp1).1
    have ft' := (𝒝.1 hp2).1
    have jx' := (𝒝.1 hp3).1
    let Sw := S.image Prod.swap
    have hSw : ∀ p ∈ Sw, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
        Disjoint p.1 p.2 /\ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = -d := by
      intro p hp
      rcases 𝒡.1 hp with ⟨⟨P, Q⟩, hq, rfl⟩
      have h := hS (P, Q) hq
      exact ⟨h.2.1, h.1, h.2.2.1.symm, by dsimp [Prod.swap]; linear_combination -h.2.2.2⟩
    have h13 : p1 ≠ p3 := fun h => by
      subst h; exact (di p1 hp3).1 (cw p1 hp1).1
    have h23 : p2 ≠ p3 := fun h => by
      subst h; exact (di p2 hp3).1 (cw p2 hp2).1
    exact ed ae hv (neg_ne_zero.2 hd0) Sw hSw
      (𝓀 _ hp0)
      (𝓀 _ (𝒜.1 ie').2)
      (𝓀 _ (𝒜.1 ft').2)
      (𝓀 _ (𝒜.1 jx').2)
      (fun h => (𝒜.1 ie').1 (Prod.swap_injective h))
      (fun h => (𝒜.1 ft').1 (Prod.swap_injective h))
      (fun h => (𝒜.1 jx').1 (Prod.swap_injective h))
      (fun h => hne12 (Prod.swap_injective h))
      (fun h => h13 (Prod.swap_injective h))
      (fun h => h23 (Prod.swap_injective h))
      ⟨(cw p1 hp1).2, (cw p1 hp1).1⟩
      ⟨(cw p2 hp2).2, (cw p2 hp2).1⟩
      ⟨(di p3 hp3).2, (di p3 hp3).1⟩
lemma self_multiset_repr {N : ℕ} (A : Fs (Zm N)) :
    ∀ x ∈ A, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = 1 /\ P.sum = x := by
  intro x hx
  exact ⟨{x}, fun a ha => (𝕀.1 ha) ▸ hx, by simp, by simp⟩
lemma add_multiset_repr {N : ℕ} {A X Y : Fs (Zm N)} {k1 k2 : ℕ}
    (hX : ∀ x ∈ X, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = k1 /\ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Ms (Zm N), (∀ a ∈ Q, a ∈ A) /\ Q.card = k2 /\ Q.sum = y) :
    ∀ z ∈ X + Y, ∃ R : Ms (Zm N), (∀ a ∈ R, a ∈ A) /\ R.card = k1 + k2 /\ R.sum = z := by
  intro z hz
  rcases 𝓃.1 hz with ⟨x, hx, y, hy, rfl⟩
  rcases hX x hx with ⟨P, hP, hPc, hPs⟩
  rcases hY y hy with ⟨Q, hQ, hQc, hQs⟩
  refine ⟨P + Q, fun a ha => ?_, by rw [𝓪, hPc, hQc],
    by rw [𝓭, hPs, hQs]⟩
  rw [𝓗] at ha
  rcases ha with ha | ha
  · exact hP a ha
  · exact hQ a ha
lemma complement_inter_le {N : ℕ} (ae : N % 2 = 1) {A X Y : Fs (Zm N)}
    (hv : IsValidMod A) {k1 k2 : ℕ} (hk : k1 + k2 = #A)
    (hX : ∀ x ∈ X, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = k1 /\ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Ms (Zm N), (∀ a ∈ Q, a ∈ A) /\ Q.card = k2 /\ Q.sum = y) :
    #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y := by
    apply 𝒩
    intro a b hab; linear_combination -hab
  have huni : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ 𝔚 (Zm N) := 𝔁 _
      _ = N := 𝔲 N
  have ff : X ∩ Y' ⊆ (A.powersetCard k1).image (fun U => ∑ u ∈ U, u) := by
    intro x hx
    rcases 𝓅.1 hx with ⟨hxX, hxY'⟩
    rcases 𝒡.1 hxY' with ⟨y, hyY, hyx⟩
    rcases hX x hxX with ⟨P, hP, hPc, hPs⟩
    rcases hY y hyY with ⟨Q, hQ, hQc, hQs⟩
    have hPQ : ∀ a ∈ P + Q, a ∈ A := by
      intro a ha; rw [𝓗] at ha
      rcases ha with ha | ha
      · exact hP a ha
      · exact hQ a ha
    have qe := af hv (P + Q) hPQ A (𝓓 A)
      (by rw [𝓪, hPc, hQc, hk])
      (by rw [𝓭, hPs, hQs]; linear_combination -hyx)
    have pc : P.Nodup := by
      have yc : P ≤ A.val := by rw [← qe]; exact 𝔜 P Q
      exact 𝔢 yc A.nodup
    let U : Fs (Zm N) := ⟨P, pc⟩
    have px : U ∈ A.powersetCard k1 := by
      rw [𝒞]
      exact ⟨fun a ha => hP a ha, hPc⟩
    exact 𝒡.2 ⟨U, px, by rw [← az]; exact hPs⟩
  have os : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #((A.powersetCard k1).image (fun U => ∑ u ∈ U, u)) := 𝒱 ff
      _ = (#A).choose k1 := av hv k1
  have hcu := 𝓫 X Y'
  omega
lemma un {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)} (hv : IsValidMod A) :
    #A + (#A).choose 2 ≤ #(A + A) := by
  classical
  let D2 := A.image (fun a => 2 * a)
  let S2 := (A.powersetCard 2).image (fun P => ∑ x ∈ P, x)
  have hD2 : #D2 = #A := 𝒩 A (fn ae)
  have hS2 : #S2 = (#A).choose 2 := av hv 2
  have hdj : Disjoint D2 S2 := by
    rw [𝒠]
    intro g hg1 hg2
    rcases 𝒡.1 hg1 with ⟨c, hc, rfl⟩
    rcases 𝒡.1 hg2 with ⟨P, hP, iq⟩
    rw [𝒞] at hP
    obtain ⟨a, haP⟩ := 𝒧.1 (by omega : 0 < #P)
    obtain ⟨b, hba, bl⟩ := ac hP.2 haP
    rw [bl, 𝒪 hba.symm] at iq
    have h3 := aj ae hv (hP.1 (by rw [bl]; simp)) (hP.1 (by rw [bl]; simp))
      hc iq
    exact hba (by rw [h3.1, h3.2])
  have be : D2 ∪ S2 ⊆ A + A := by
    intro g hg
    rcases 𝒻.1 hg with hg | hg
    · rcases 𝒡.1 hg with ⟨a, ha, rfl⟩
      exact 𝓃.2 ⟨a, ha, a, ha, by ring⟩
    · rcases 𝒡.1 hg with ⟨P, hP, rfl⟩
      rw [𝒞] at hP
      obtain ⟨a, haP⟩ := 𝒧.1 (by omega : 0 < #P)
      obtain ⟨b, hba, bl⟩ := ac hP.2 haP
      rw [bl, 𝒪 hba.symm]
      exact 𝓃.2 ⟨a, hP.1 (by rw [bl]; simp), b, hP.1 (by rw [bl]; simp), rfl⟩
  calc #A + (#A).choose 2 = #D2 + #S2 := by rw [hD2, hS2]
    _ = #(D2 ∪ S2) := (𝒰 hdj).symm
    _ ≤ #(A + A) := 𝒱 be
lemma bv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [𝒝, 𝓄]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [𝒸 rfl h1, 𝔞]
  refine 𝒸 rfl fun g _ => ?_
  rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
lemma ay {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 /\ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [𝓅, 𝒝, 𝓄]
    exact ⟨fun ⟨hg1, hg2⟩ => ⟨⟨p.1, (𝒨.1 hp).1, hg1⟩, hg1, hg2⟩, fun h => h.2⟩
  rw [𝒸 rfl h1, 𝔞]
  refine 𝒸 rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have dp : #(B.offDiag) = #B * (#B - 1) := by
    have := 𝓏 (s := B)
    have hmul : #B * #B - #B = #B * (#B - 1) := by
      cases hb : #B with
      | zero => simp
      | succ k => simp [𝓯]
    omega
  rw [← dp, ← 𝓆, 𝒵, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [𝒝, 𝒨, B]
  tauto
lemma dj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    2 * ∑ z ∈ A, #(F z) ≤ 2 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [bv, ay, 𝓮]
  have h2U : 2 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 2 := by
    rw [𝒵, smul_eq_mul, mul_comm]
  rw [h2U, ← 𝒴]
  refine 𝓐 fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · simp only [𝓽]; nlinarith
lemma fv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [bv, ay, 𝓮]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [𝒵, smul_eq_mul, mul_comm]
  rw [h6U, ← 𝒴]
  refine 𝓐 fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · simp only [𝓽]; nlinarith
lemma card_sum3_bound {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)} (hv : IsValidMod A) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : Zm N -> Fs (Zm N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image (fun P => ∑ x ∈ P, x)
  have rl : ∀ z ∈ A, #(T z) = #A := fun z _ => by
    apply 𝒩
    intro a b hab; linear_combination hab
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [𝒸 rfl rl, 𝒵, smul_eq_mul]
  let bh := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let cd := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #bh + #cd = #A * (#A - 1) := by
    have h1 := 𝒶 (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #bh + #cd = #A.offDiag at h1
    have h2 := 𝓏 (s := A)
    have h3 : #A * #A - #A = #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [𝓯]
    omega
  have le : ∀ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤
      if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then 1 else 0 := by
    intro p hp
    rcases 𝒨.1 hp with ⟨hp1, hp2, hne⟩
    split_ifs with hL
    · rw [𝓴]
      intro g1 hg1 g2 hg2
      rcases 𝓅.1 hg1 with ⟨h11, h12⟩
      rcases 𝓅.1 hg2 with ⟨h21, h22⟩
      rcases 𝒡.1 h11 with ⟨a1, ha1, rfl⟩
      rcases 𝒡.1 h12 with ⟨b1, hb1, eg⟩
      rcases 𝒡.1 h21 with ⟨a2, ha2, rfl⟩
      rcases 𝒡.1 h22 with ⟨b2, hb2, ii⟩
      have xj : b1 - a1 = 2 * (p.1 - p.2) := by linear_combination eg
      have hba2 : b2 - a2 = 2 * (p.1 - p.2) := by linear_combination ii
      have mm : b1 ≠ a1 := by
        intro h; subst h
        have : 2 * p.1 = 2 * p.2 := by linear_combination -xj
        exact hne (ak ae this)
      have hdi := ah ae hv hb1 ha1 hb2 ha2 mm (by rw [xj, hba2])
      rw [hdi.2]
    · rw [𝕕, 𝓰, 𝓚]
      intro g hg
      rcases 𝓅.1 hg with ⟨hg1, hg2⟩
      rcases 𝒡.1 hg1 with ⟨a, ha, rfl⟩
      rcases 𝒡.1 hg2 with ⟨b, hb, heq⟩
      exact hL ⟨b, hb, a, ha, by linear_combination -heq⟩
  have lf : ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤ #bh := by
    calc ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2)
        ≤ ∑ p ∈ A.offDiag, (if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then (1 : ℕ) else 0) := 𝓐 le
      _ = #bh := by rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
  have jz := dj A T
  rw [hS1] at jz
  have hR3_2 : 2 * (#A + (#A).choose 2) + #cd ≤ 2 * #R3 := by
    have kq : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [𝓸, 𝓹]
      exact (𝓲 #A).two_dvd
    have hsq : #A * #A = #A + #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [𝓯]; ring
    change 2 * (#A * #A) ≤ 2 * #R3 + _ at jz
    omega
  have hdj : Disjoint R3 S3 := by
    rw [𝒠]
    intro g hg1 hg2
    rcases 𝓄.1 hg1 with ⟨z, hz, hgT⟩
    rcases 𝒡.1 hgT with ⟨y, hy, rfl⟩
    rcases 𝒡.1 hg2 with ⟨P, hP, iq⟩
    rw [𝒞] at hP
    obtain ⟨u, huP⟩ := 𝒧.1 (by omega : 0 < #P)
    have yd : #(P.erase u) = 2 := by rw [𝒣 huP, hP.2]
    obtain ⟨v, hvPe⟩ := 𝒧.1 (by omega : 0 < #(P.erase u))
    obtain ⟨w, hwv, hPeeq⟩ := ac yd hvPe
    have hvu : v ≠ u := (𝒜.1 hvPe).1
    have hwu : w ≠ u := (𝒜.1 (by rw [hPeeq]; simp)).1
    have bl : P = insert u {v, w} := by rw [← hPeeq, 𝓒 huP]
    have me : u ∉ ({v, w} : Fs (Zm N)) := by simp [hvu.symm, hwu.symm]
    rw [bl, 𝒾 me, 𝒪 hwv.symm] at iq
    exact ao hv hz hy (hP.1 huP)
      (hP.1 (𝒜.1 hvPe).2) (hP.1 (𝒜.1 (by rw [hPeeq]; simp)).2)
      hvu.symm hwu.symm hwv.symm (by linear_combination -iq)
  have be : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases 𝒻.1 hg with hg | hg
    · rcases 𝓄.1 hg with ⟨z, hz, hgT⟩
      rcases 𝒡.1 hgT with ⟨y, hy, rfl⟩
      have hzz : z + z ∈ A + A := 𝓃.2 ⟨z, hz, z, hz, rfl⟩
      exact 𝓃.2 ⟨z + z, hzz, y, hy, by ring⟩
    · rcases 𝒡.1 hg with ⟨P, hP, rfl⟩
      rw [𝒞] at hP
      obtain ⟨u, huP⟩ := 𝒧.1 (by omega : 0 < #P)
      have yd : #(P.erase u) = 2 := by rw [𝒣 huP, hP.2]
      obtain ⟨v, hvPe⟩ := 𝒧.1 (by omega : 0 < #(P.erase u))
      obtain ⟨w, hwv, hPeeq⟩ := ac yd hvPe
      have hvu : v ≠ u := (𝒜.1 hvPe).1
      have hwu : w ≠ u := (𝒜.1 (by rw [hPeeq]; simp)).1
      have bl : P = insert u {v, w} := by rw [← hPeeq, 𝓒 huP]
      have me : u ∉ ({v, w} : Fs (Zm N)) := by simp [hvu.symm, hwu.symm]
      rw [bl, 𝒾 me, 𝒪 hwv.symm]
      have huv : u + v ∈ A + A :=
        𝓃.2 ⟨u, hP.1 huP, v, hP.1 (𝒜.1 hvPe).2, rfl⟩
      exact 𝓃.2 ⟨u + v, huv, w, hP.1 (𝒜.1 (by rw [hPeeq]; simp)).2,
        by ring⟩
  have aaj : #S3 = (#A).choose 3 := av hv 3
  have xf : #R3 + #S3 ≤ #(A + A + A) := by
    rw [← 𝒰 hdj]
    exact 𝒱 be
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #cd ≤ 2 * #(A + A + A)
  omega
lemma bound_n_le_6 {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hle : #A ≤ 6) : 2 ^ #A ≤ N + 1 := by
  have : NeZero N := ⟨by omega⟩
  have h1 := self_multiset_repr A
  have h2 := add_multiset_repr h1 h1
  have h3 := add_multiset_repr h2 h1
  have hs2 := un ae hv
  have hs3 := card_sum3_bound ae hv
  have h22 : 𝓑 2 2 = 1 := by decide
  have h32 : 𝓑 3 2 = 3 := by decide
  have h42 : 𝓑 4 2 = 6 := by decide
  have h52 : 𝓑 5 2 = 10 := by decide
  have h53 : 𝓑 5 3 = 10 := by decide
  have h62 : 𝓑 6 2 = 15 := by decide
  have h63 : 𝓑 6 3 = 20 := by decide
  have hn : #A = 0 \/ #A = 1 \/ #A = 2 \/ #A = 3 \/ #A = 4 \/ #A = 5 \/ #A = 6 := by omega
  rcases hn with h | h | h | h | h | h | h
  · rw [h]; omega
  · rw [h]; omega
  · rw [h, h22] at hs2
    rw [h]
    have hleN : #(A + A) ≤ N := by
      calc #(A + A) ≤ 𝔚 (Zm N) := 𝔁 _
        _ = N := 𝔲 N
    omega
  · have hc := complement_inter_le ae hv (by omega : 2 + 1 = #A) h2 h1
    rw [h, h32] at hs2 hc; rw [h]; omega
  · have hc := complement_inter_le ae hv (by omega : 2 + 2 = #A) h2 h2
    rw [h, h42] at hs2 hc; rw [h]; omega
  · have hc := complement_inter_le ae hv (by omega : 3 + 2 = #A) h3 h2
    rw [h, h52] at hs2; rw [h, h52, h53] at hs3; rw [h, h53] at hc; rw [h]; omega
  · have hc := complement_inter_le ae hv (by omega : 3 + 3 = #A) h3 h3
    rw [h, h62, h63] at hs3; rw [h, h63] at hc; rw [h]; omega
lemma cx {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {z1 z2 : Zm N} (_hz1 : z1 ∈ A) (_hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ 3 := by
  classical
  let d := 2 * (z1 - z2)
  have hd0 : d ≠ 0 := fun h => hne (ak ae (by linear_combination h))
  let kd := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let kc := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let iv := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 /\ (∑ x ∈ pq.2, x) - (∑ x ∈ pq.1, x) = d
  have rp : #iv ≤ 3 := by
    apply lq ae hv hd0 iv
    intro pq hpq
    have h := 𝒝.1 hpq
    have hp := 𝓋.1 h.1
    exact ⟨hp.1, hp.2, h.2.1, h.2.2⟩
  have be : kd ∩ kc ⊆ iv.image (fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := by
    intro g hg
    rcases 𝓅.1 hg with ⟨hg1, hg2⟩
    rcases 𝒡.1 hg1 with ⟨P, hP, rfl⟩
    rcases 𝒡.1 hg2 with ⟨Q, hQ, dd⟩
    have cf : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = d := by linear_combination dd
    have hdj : Disjoint P Q := by
      by_contra hnd
      rcases 𝒢.1 hnd with ⟨x, hxP, hxQ⟩
      obtain ⟨a, hax, bl⟩ := ac (𝒞.1 hP).2 hxP
      obtain ⟨c, hcx, dd'⟩ := ac (𝒞.1 hQ).2 hxQ
      rw [bl, dd', 𝒪 hax.symm, 𝒪 hcx.symm] at cf
      have haA : a ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
      have hcA : c ∈ A := (𝒞.1 hQ).1 (by rw [dd']; simp)
      exact hU ⟨c, hcA, a, haA, by linear_combination -cf⟩
    exact 𝒡.2 ⟨(P, Q), 𝒝.2 ⟨𝓋.2 ⟨hP, hQ⟩, hdj, cf⟩, rfl⟩
  calc #(kd ∩ kc) ≤ #(iv.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := 𝒱 be
    _ ≤ #iv := 𝓶
    _ ≤ 3 := rp
lemma cy {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {z1 z2 : Zm N} (_hz1 : z1 ∈ A) (_hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤
      (#A - 2) + if (∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (z1 - z2) = c0 - a0 /\
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b /\ b ≠ c0 /\ d ≠ a0) then 1 else 0 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have im : c0 ≠ a0 := by
    intro h; subst h
    have : 2 * z1 = 2 * z2 := by linear_combination hca
    exact hne (ak ae this)
  let kd := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let kc := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  have xw : #Sh ≤ #A - 2 := by
    have h1 : #(A.erase c0 |>.erase a0) = #A - 2 := by
      rw [𝒣 (𝒜.2 ⟨im.symm, ha0⟩), 𝒣 hc0]; omega
    calc #Sh ≤ #(A.erase c0 |>.erase a0) := 𝓶
      _ = #A - 2 := h1
  let Rem := (kd ∩ kc) \ Sh
  have ss : #Rem ≤ if (∃ c0' ∈ A, ∃ a0' ∈ A, 2 * (z1 - z2) = c0' - a0' /\
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0' - a0') = d - b /\ b ≠ c0' /\ d ≠ a0') then 1 else 0 := by
    have gd : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A,
        2 * (c0 - a0) = d - b /\ b ≠ c0 /\ d ≠ a0 /\ g = 2 * z1 + c0 + b := by
      intro g hg
      have hgI := (𝓍.1 hg).1
      have hgN := (𝓍.1 hg).2
      rcases 𝓅.1 hgI with ⟨hg1, hg2⟩
      rcases 𝒡.1 hg1 with ⟨P, hP, rfl⟩
      rcases 𝒡.1 hg2 with ⟨Q, hQ, dd⟩
      have cf : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = c0 - a0 := by linear_combination dd + hca
      have hdj : Disjoint P Q := by
        by_contra hnd
        rcases 𝒢.1 hnd with ⟨x, hxP, hxQ⟩
        obtain ⟨a, hax, bl⟩ := ac (𝒞.1 hP).2 hxP
        obtain ⟨c, hcx, dd'⟩ := ac (𝒞.1 hQ).2 hxQ
        rw [bl, dd', 𝒪 hax.symm, 𝒪 hcx.symm] at cf
        have haA : a ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
        have hcA : c ∈ A := (𝒞.1 hQ).1 (by rw [dd']; simp)
        rcases ah ae hv hc0 ha0 hcA haA im (by linear_combination -cf) with ⟨rfl, rfl⟩
        have hxA : x ∈ A := (𝒞.1 hP).1 hxP
        have hxmem : x ∈ (A.erase c0).erase a0 :=
          𝒜.2 ⟨hax.symm, 𝒜.2 ⟨hcx.symm, hxA⟩⟩
        apply hgN
        refine 𝒡.2 ⟨x, hxmem, ?_⟩
        rw [bl, 𝒪 hax.symm]; ring
      have hPc := (𝒞.1 hP).2
      have hQc := (𝒞.1 hQ).2
      have qd := (𝒞.1 hP).1
      have qc := (𝒞.1 hQ).1
      have rj : a0 ∈ Q := by
        by_contra ha0_not
        let Q' := insert a0 Q
        have hQ'c : #Q' = 3 := by rw [𝒳 ha0_not, hQc]
        have hQ's : ∑ x ∈ Q', x = a0 + ∑ x ∈ Q, x := 𝒾 ha0_not
        let P' : Ms (Zm N) := c0 ::ₘ P.val
        have hP'A : ∀ x ∈ P', x ∈ A := by
          intro x hx; rw [𝓾] at hx
          rcases hx with rfl | hx; exact hc0; exact qd hx
        have bo := af hv P' hP'A Q' (𝓌 ha0 qc)
          (by rw [𝕉, 𝓜, hPc, hQ'c])
          (by rw [𝓵, az, hQ's]; linear_combination -cf)
        obtain ⟨u, huP⟩ := 𝒧.1 (by omega : 0 < #P)
        obtain ⟨v, hvu, bl⟩ := ac hPc huP
        have huQ' : u ∈ Q' := by
          have : u ∈ Q'.val := by rw [← bo]; exact 𝔃 huP
          exact this
        have hvQ' : v ∈ Q' := by
          have : v ∈ Q'.val := by rw [← bo]; exact 𝔃 (by rw [bl]; simp)
          exact this
        have vn : u = a0 := (𝒦.1 huQ').resolve_right (𝒠.1 hdj huP)
        have vm : v = a0 := (𝒦.1 hvQ').resolve_right
          (𝒠.1 hdj (by rw [bl]; simp))
        exact hvu (by rw [vn, vm])
      have zy : c0 ∈ P := by
        by_contra hc0_not
        let P' := insert c0 P
        have hP'c : #P' = 3 := by rw [𝒳 hc0_not, hPc]
        have hP's : ∑ x ∈ P', x = c0 + ∑ x ∈ P, x := 𝒾 hc0_not
        let Q' : Ms (Zm N) := a0 ::ₘ Q.val
        have hQ'A : ∀ x ∈ Q', x ∈ A := by
          intro x hx; rw [𝓾] at hx
          rcases hx with rfl | hx; exact ha0; exact qc hx
        have bo := af hv Q' hQ'A P' (𝓌 hc0 qd)
          (by rw [𝕉, 𝓜, hQc, hP'c])
          (by rw [𝓵, az, hP's]; linear_combination cf)
        obtain ⟨u, huQ⟩ := 𝒧.1 (by omega : 0 < #Q)
        obtain ⟨v, hvu, dd'⟩ := ac hQc huQ
        have huP' : u ∈ P' := by
          have : u ∈ P'.val := by rw [← bo]; exact 𝔃 huQ
          exact this
        have hvP' : v ∈ P' := by
          have : v ∈ P'.val := by rw [← bo]; exact 𝔃 (by rw [dd']; simp)
          exact this
        have vn : u = c0 := (𝒦.1 huP').resolve_right (𝓊.1 hdj huQ)
        have vm : v = c0 := (𝒦.1 hvP').resolve_right
          (𝓊.1 hdj (by rw [dd']; simp))
        exact hvu (by rw [vn, vm])
      obtain ⟨b, hbc0, bl⟩ := ac hPc zy
      obtain ⟨d, hda0, dd'⟩ := ac hQc rj
      have hbA : b ∈ A := qd (by rw [bl]; simp)
      have hdA : d ∈ A := qc (by rw [dd']; simp)
      rw [bl, dd', 𝒪 hbc0.symm, 𝒪 hda0.symm] at cf
      refine ⟨d, hdA, b, hbA, by linear_combination -cf, hbc0, hda0, ?_⟩
      rw [bl, 𝒪 hbc0.symm]; ring
    split_ifs with hex
    · rw [𝓴]
      intro g1 hg1 g2 hg2
      rcases gd g1 hg1 with ⟨d1, hd1, b1, hb1, eg, _, _, rfl⟩
      rcases gd g2 hg2 with ⟨d2, hd2, b2, hb2, ii, _, _, rfl⟩
      have xa : d1 ≠ b1 := by
        intro h; subst h
        have : 2 * c0 = 2 * a0 := by linear_combination eg
        exact im (ak ae this)
      have hdi := ah ae hv hd1 hb1 hd2 hb2 xa (by rw [← eg, ← ii])
      rw [hdi.2]
    · rw [𝕕, 𝓰, 𝓚]
      intro g hg
      rcases gd g hg with ⟨d, hd, b, hb, heq, hbc0, hda0, _⟩
      exact hex ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, heq, hbc0, hda0⟩
  have hcu : #(kd ∩ kc) ≤ #Sh + #Rem := by
    have be : kd ∩ kc ⊆ Sh ∪ Rem := fun x hx => by
      by_cases hxSh : x ∈ Sh
      · exact 𝓛 _ hxSh
      · exact 𝔝 _ (𝓍.2 ⟨hx, hxSh⟩)
    calc #(kd ∩ kc) ≤ #(Sh ∪ Rem) := 𝒱 be
      _ ≤ #Sh + #Rem := 𝔨 _ _
  exact le_trans hcu (𝕨 xw ss)
lemma lu {n c2 c3 c4 L U Alive li R4 S4 S2 : ℕ}
    (hn2 : 2 ≤ n) (hLU : L + U = n * (n - 1)) (hLD : Alive + li = L)
    (hS2 : S2 ≤ (n - 2) * L + Alive + 3 * U)
    (jz : 2 * n * n * (n - 1) ≤ 6 * R4 + S2)
    (h4A : R4 + c4 ≤ S4)
    (kq : 2 * c2 = n * (n - 1))
    (pt : 6 * c3 = n * (n - 1) * (n - 2)) :
    6 * (n + c2 + c3 + c4) + (n - 1) * U + li ≤ 6 * S4 + 6 * n + 3 * U := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [𝓽] at hLU hS2 jz kq pt ⊢
  have h1 : m + 2 - 1 = m + 1 := by omega
  rw [h1] at hLU jz kq pt ⊢
  nlinarith
lemma ce {N : ℕ} [NeZero N] (S : Fs (Zm N × Zm N))
    (hinv : ∀ p ∈ S, p.swap ∈ S /\ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [𝒠]
    intro p hp1 hp2
    have h1 := (𝒝.1 hp1).2
    have h2 := (𝒝.1 hp2).2
    omega
  have xb : S1 ∪ S2 = S := by
    ext p
    simp only [𝒻, 𝒝, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have acq : p.1.val ≠ p.2.val := fun hv => hne (𝓠 N hv)
      rcases lt_or_gt_of_ne acq with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [𝒝, 𝒡, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩
      exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  have dp : #S2 = #S1 := by
    rw [heq, 𝒩 S1 Prod.swap_injective]
  refine ⟨#S1, ?_⟩
  rw [← xb, 𝒰 hdj, dp]
lemma card_sum4_bound {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn2 : 2 ≤ #A) :
    6 * (#A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4) +
      (#A - 1) * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) /\
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 /\
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b /\ b ≠ c0 /\ d ≠ a0) ≤
      6 * #(A + A + A + A) + 6 * #A +
      3 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  let S : Zm N -> Fs (Zm N) := fun z => (A.powersetCard 2).image (fun P => 2 * z + ∑ x ∈ P, x)
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image (fun P => ∑ x ∈ P, x)
  have rm : ∀ z ∈ A, #(S z) = (#A).choose 2 := fun z _ => by
    rw [𝒷]
    · exact 𝔄 2 A
    · intro P hP Q hQ heq
      exact bf hv 2 hP hQ (by linear_combination heq)
  have hS1 : 4 * ∑ z ∈ A, #(S z) = 2 * #A * #A * (#A - 1) := by
    rw [𝒸 rfl rm, 𝒵, smul_eq_mul]
    have kq : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [𝓸, 𝓹]
      exact (𝓲 #A).two_dvd
    calc 4 * (#A * (#A).choose 2) = 2 * #A * (2 * (#A).choose 2) := by ring
      _ = 2 * #A * (#A * (#A - 1)) := by rw [kq]
      _ = 2 * #A * #A * (#A - 1) := by ring
  let P_L : Zm N × Zm N -> Prop := fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let fw : Zm N × Zm N -> Prop := fun p =>
    ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 /\
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b /\ b ≠ c0 /\ d ≠ a0
  let bh := A.offDiag.filter P_L
  let cd := A.offDiag.filter (fun p => ¬ P_L p)
  let ni := A.offDiag.filter (fun p => P_L p /\ ¬ fw p)
  let ez := A.offDiag.filter (fun p => P_L p /\ fw p)
  have hLU : #bh + #cd = #A * (#A - 1) := by
    have h1 := 𝒶 (s := A.offDiag) P_L
    change #bh + #cd = #A.offDiag at h1
    have h2 := 𝓏 (s := A)
    have h3 : #A * #A - #A = #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [𝓯]
    omega
  have hLD : #ez + #ni = #bh := by
    have h1 := 𝒶 (s := bh) fw
    have e1 : bh.filter fw = ez := by
      ext p; simp [bh, ez, and_assoc]
    have e2 : bh.filter (fun p => ¬ fw p) = ni := by
      ext p; simp [bh, ni, and_assoc]
    rw [e1, e2] at h1; exact h1
  have lf : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤
      (#A - 2) * #bh + #ez + 3 * #cd := by
    have hpt : ∀ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤
        (if P_L p then #A - 2 else 0) + (if P_L p /\ fw p then 1 else 0) +
        (if ¬ P_L p then 3 else 0) := by
      intro p hp
      rcases 𝒨.1 hp with ⟨hp1, hp2, hne⟩
      by_cases hL : P_L p
      · have h := cy ae hv hp1 hp2 hne hL
        by_cases hG : fw p
        · rw [if_pos hG] at h
          rw [if_pos hL, if_pos ⟨hL, hG⟩, if_neg (not_not.2 hL), add_zero]
          exact h
        · rw [if_neg hG, add_zero] at h
          rw [if_pos hL, if_neg (fun h' => hG h'.2), if_neg (not_not.2 hL), add_zero, add_zero]
          exact h
      · have h := cx ae hv hp1 hp2 hne hL
        rw [if_neg hL, if_neg (fun h' => hL h'.1), if_pos hL, zero_add, zero_add]
        exact h
    calc ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2)
        ≤ ∑ p ∈ A.offDiag, ((if P_L p then #A - 2 else 0) +
            (if P_L p /\ fw p then 1 else 0) + (if ¬ P_L p then 3 else 0)) := 𝓐 hpt
      _ = (#A - 2) * #bh + #ez + 3 * #cd := by
          rw [𝒴, 𝒴,
            ← 𝓆, ← 𝓆, ← 𝓆]
          simp [bh, ez, cd, smul_eq_mul, mul_comm]
  have jz := fv A S
  rw [hS1] at jz
  have hdj : Disjoint R4 S4 := by
    rw [𝒠]
    intro g hg1 hg2
    rcases 𝓄.1 hg1 with ⟨z, hz, hgS⟩
    rcases 𝒡.1 hgS with ⟨P, hP, rfl⟩
    rcases 𝒡.1 hg2 with ⟨Q, hQ, fg⟩
    rw [𝒞] at hP hQ
    let M : Ms (Zm N) := z ::ₘ z ::ₘ P.val
    have hMA : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp [M] at hx
      rcases hx with rfl | hx; exact hz; exact hP.1 hx
    have bo := af hv M hMA Q hQ.1
      (by simp [M, hP.2, hQ.2])
      (by simp [M]; linear_combination -fg)
    have jy : M.count z = Q.val.count z := by rw [bo]
    have h1 : 2 ≤ M.count z := by simp [M]
    have h2 : Q.val.count z ≤ 1 := 𝒹.1 Q.nodup z
    omega
  have be : R4 ∪ S4 ⊆ A + A + A + A := by
    intro g hg
    rcases 𝒻.1 hg with hg | hg
    · rcases 𝓄.1 hg with ⟨z, hz, hgS⟩
      rcases 𝒡.1 hgS with ⟨P, hP, rfl⟩
      rw [𝒞] at hP
      obtain ⟨a, haP⟩ := 𝒧.1 (by omega : 0 < #P)
      obtain ⟨b, hba, bl⟩ := ac hP.2 haP
      rw [bl, 𝒪 hba.symm]
      have hzz : z + z ∈ A + A := 𝓃.2 ⟨z, hz, z, hz, rfl⟩
      have hzza : (z + z) + a ∈ A + A + A :=
        𝓃.2 ⟨z + z, hzz, a, hP.1 (by rw [bl]; simp), rfl⟩
      exact 𝓃.2 ⟨(z + z) + a, hzza, b, hP.1 (by rw [bl]; simp), by ring⟩
    · rcases 𝒡.1 hg with ⟨Q, hQ, rfl⟩
      rw [𝒞] at hQ
      obtain ⟨a, haQ⟩ := 𝒧.1 (by omega : 0 < #Q)
      have hc1 : #(Q.erase a) = 3 := by rw [𝒣 haQ, hQ.2]
      obtain ⟨b, pu⟩ := 𝒧.1 (by omega : 0 < #(Q.erase a))
      have hc2 : #((Q.erase a).erase b) = 2 := by rw [𝒣 pu, hc1]
      obtain ⟨c, hcQ2⟩ := 𝒧.1 (by omega : 0 < #((Q.erase a).erase b))
      obtain ⟨d, hdc, ee⟩ := ac hc2 hcQ2
      have db : Q.erase a = insert b {c, d} := by rw [← ee, 𝓒 pu]
      have dd : Q = insert a (insert b {c, d}) := by rw [← db, 𝓒 haQ]
      have hb_not : b ∉ ({c, d} : Fs (Zm N)) := by
        rw [← ee]; exact 𝓈 b (Q.erase a)
      have ka : a ∉ insert b ({c, d} : Fs (Zm N)) := by
        rw [← db]; exact 𝓈 a Q
      rw [dd, 𝒾 ka, 𝒾 hb_not, 𝒪 hdc.symm]
      have haA : a ∈ A := hQ.1 haQ
      have hbA : b ∈ A := hQ.1 (𝒜.1 pu).2
      have hcA : c ∈ A := hQ.1 (𝒜.1 (𝒜.1 hcQ2).2).2
      have hdA : d ∈ A := hQ.1 (𝒜.1 (𝒜.1 (by rw [ee]; simp)).2).2
      have hab : a + b ∈ A + A := 𝓃.2 ⟨a, haA, b, hbA, rfl⟩
      have habc : (a + b) + c ∈ A + A + A := 𝓃.2 ⟨a + b, hab, c, hcA, rfl⟩
      exact 𝓃.2 ⟨(a + b) + c, habc, d, hdA, by ring⟩
  have aai : #S4 = (#A).choose 4 := av hv 4
  have h4A : #R4 + (#A).choose 4 ≤ #(A + A + A + A) := by
    rw [← aai, ← 𝒰 hdj]
    exact 𝒱 be
  have kq : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [𝓸, 𝓹]
    exact (𝓲 #A).two_dvd
  have pt : 6 * (#A).choose 3 = #A * (#A - 1) * (#A - 2) := by
    obtain ⟨m, hm⟩ : ∃ m, #A = m + 2 := ⟨#A - 2, by omega⟩
    rw [hm]
    have h3 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h3
    simp only [𝓽] at h3 ⊢
    have h1 : m + 2 - 1 = m + 1 := by omega
    rw [h1, Nat.sub_zero] at h3
    rw [h1]
    nlinarith
  exact lu hn2 hLU hLD lf jz h4A kq pt
lemma gv {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn : #A = 7)
    (hU : 8 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)) :
    2 ^ 7 ≤ N + 1 := by
  have h1 := self_multiset_repr A
  have h2 := add_multiset_repr h1 h1
  have h3 := add_multiset_repr h2 h1
  have h4 := add_multiset_repr h3 h1
  have hc := complement_inter_le ae hv (by omega : 4 + 3 = #A) h4 h3
  have hs3 := card_sum3_bound ae hv
  have hs4 := card_sum4_bound ae hv (by omega)
  have h72 : 𝓑 7 2 = 21 := by decide
  have h73 : 𝓑 7 3 = 35 := by decide
  have h74 : 𝓑 7 4 = 35 := by decide
  rw [hn, h74] at hc
  rw [hn, h72, h73] at hs3
  rw [hn, h72, h73, h74] at hs4
  omega
lemma card_sum4_of_U_ord_ge_n {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn : 9 ≤ #A)
    (hU : #A ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)) :
    ∑ j ∈ 𝕐 1 4, (#A).choose j ≤ #(A + A + A + A) := by
  have hs4 := card_sum4_bound ae hv (by omega)
  have bk : ∑ j ∈ 𝕐 1 4, (#A).choose j =
      #A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4 := by
    have hIcc : 𝕐 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp [𝒾, Nat.choose_one_right]
    ring
  rw [bk]
  set Uo := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
  have xs : Even Uo := by
    have : NeZero N := ⟨by omega⟩
    apply ce
    rintro ⟨a, b⟩ hp
    rcases 𝒝.1 hp with ⟨hpO, hUa⟩
    rcases 𝒨.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨𝒝.2 ⟨𝒨.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
    · rintro ⟨u, hu, v, hv', heq⟩
      exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
    · intro h
      exact hne (Prod.mk.inj h).1.symm
  rcases xs with ⟨U, hUe⟩
  have fs : (#A - 1) * Uo = (#A - 4) * Uo + 3 * Uo := by
    have h1 : #A - 1 = (#A - 4) + 3 := by omega
    rw [h1, add_mul]
  rw [fs] at hs4
  have h6 : 6 * #A ≤ (#A - 4) * Uo + 4 := by
    by_cases h9 : #A = 9
    · rw [h9] at hU ⊢
      have : 5 ≤ U := by omega
      omega
    · have h10 : 10 ≤ #A := by omega
      have h6le : 6 ≤ #A - 4 := by omega
      have hmul : 6 * #A ≤ (#A - 4) * Uo := Nat.mul_le_mul h6le hU
      omega
  omega
lemma rv {N : ℕ} {ε x y : Zm N} (hε : ε = 1 \/ ε = -1)
    (h : ε * x = ε * y) : x = y := by
  rcases hε with rfl | rfl
  · simpa using h
  · linear_combination -h
lemma ad {N : ℕ} (ae : N % 2 = 1) {ε x y : Zm N}
    (hε : ε = 1 \/ ε = -1) (h : 2 * ε * x = 2 * ε * y) : x = y := by
  apply rv hε
  apply ak ae
  linear_combination h
lemma bj {N : ℕ} {A : Fs (Zm N)} {x y : Zm N}
    (h : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) :
    ∃ u ∈ A, ∃ v ∈ A, 2 * (y - x) = u - v := by
  rcases h with ⟨u, hu, v, hv, heq⟩
  exact ⟨v, hv, u, hu, by linear_combination -heq⟩
lemma cv {N : ℕ} {A : Fs (Zm N)} {ε x y : Zm N}
    (hε : ε = 1 \/ ε = -1) (h : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) :
    ∃ u ∈ A, ∃ v ∈ A, 2 * ε * (x - y) = u - v := by
  rcases h with ⟨u, hu, v, hv, heq⟩
  rcases hε with rfl | rfl
  · exact ⟨u, hu, v, hv, by linear_combination heq⟩
  · exact ⟨v, hv, u, hu, by linear_combination -heq⟩
lemma bw {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {ε : Zm N} (hε : ε = 1 \/ ε = -1)
    {x y w ex ey ux vx uy vy : Zm N}
    (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A)
    (hex : ex ∈ A) (hey : ey ∈ A) (hux : ux ∈ A) (hvx : vx ∈ A) (huy : uy ∈ A) (hvy : vy ∈ A)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hexy : 2 * ε * (x - y) = ex - ey)
    (hewx : 2 * ε * (w - x) = ux - vx)
    (hewy : 2 * ε * (w - y) = uy - vy) :
    (ux = ex + 2 * ε * (w - x) /\ uy = ex + 2 * ε * (w - x)) \/
    (ux = ey /\ uy = ex) \/
    (ux = ex /\ uy = ey) \/
    (ux = ey + 2 * ε * (w - x) /\ uy = ex + 2 * ε * (w - y)) \/
    (ux = ey + 2 * ε * (w - x) /\ uy = ey + 2 * ε * (w - x) + 2 * ε * (w - y)) \/
    (ux = ey - 2 * ε * (w - y) /\ uy = ey) \/
    (ux = ex /\ uy = ex - 2 * ε * (w - x)) \/
    (ux = ex + 2 * ε * (w - y) + 2 * ε * (w - x) /\ uy = ex + 2 * ε * (w - y)) := by
  classical
  have bk : ux + vy + ex = vx + uy + ey := by linear_combination -(hewx - hewy + hexy)
  have acs : ux ≠ vx := fun h => hxw.symm (ad ae hε (by linear_combination hewx + h))
  have acr : uy ≠ vy := fun h => hyw.symm (ad ae hε (by linear_combination hewy + h))
  have ady : ex ≠ ey := fun h => hxy (ad ae hε (by linear_combination hexy + h))
  by_cases hL : ux ≠ vy /\ ux ≠ ex /\ vy ≠ ex
  ·
    let Q : Fs (Zm N) := {ux, vy, ex}
    let P : Ms (Zm N) := {vx, uy, ey}
    have hP : ∀ z ∈ P, z ∈ A := by
      intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hQ : Q ⊆ A := by
      intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have em : #Q = 3 := by simp [Q, 𝒳, hL.1, hL.2.1, hL.2.2]
    have fg : ∑ z ∈ Q, z = ux + vy + ex := by
      simp [Q, 𝒾, hL.1, hL.2.1, hL.2.2]; ring
    have bo := af hv P hP Q hQ (by rw [em]; simp [P])
      (by rw [fg]; simp [P]; linear_combination -bk)
    have sd : vx ∈ ({ux, vy, ex} : Fs (Zm N)) := by
      have : vx ∈ Q.val := by rw [← bo]; simp [P]
      exact this
    have sf : uy ∈ ({ux, vy, ex} : Fs (Zm N)) := by
      have : uy ∈ Q.val := by rw [← bo]; simp [P]
      exact this
    have sj : ey ∈ ({ux, vy, ex} : Fs (Zm N)) := by
      have : ey ∈ Q.val := by rw [← bo]; simp [P]
      exact this
    simp only [𝒦, 𝒥] at sd sf sj
    have hvx2 : vx = vy \/ vx = ex := sd.resolve_left acs.symm
    have huy2 : uy = ux \/ uy = ex := by
      rcases sf with h | h | h
      · exact Or.inl h
      · exact absurd h acr
      · exact Or.inr h
    have hey2 : ey = ux \/ ey = vy := by
      rcases sj with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h ady.symm
    rcases hvx2 with hvx_eq | hvx_eq
    ·
      rcases hey2 with hey_eq | hey_eq
      · right; left
        exact ⟨hey_eq.symm, by linear_combination -bk - hvx_eq - hey_eq⟩
      · exfalso
        have jy : P.count vy = Q.val.count vy := by rw [bo]
        have h1 : 2 ≤ P.count vy := by
          simp only [P, hvx_eq, hey_eq, 𝔺, 𝕄, 𝔹]
          split_ifs <;> omega
        have h2 : Q.val.count vy ≤ 1 := 𝒹.1 Q.nodup vy
        omega
    ·
      rcases huy2 with huy_eq | huy_eq
      · left
        have ke : ux = ex + 2 * ε * (w - x) := by linear_combination -hewx + hvx_eq
        exact ⟨ke, by rw [huy_eq, ke]⟩
      · exfalso
        have jy : P.count ex = Q.val.count ex := by rw [bo]
        have h1 : 2 ≤ P.count ex := by
          simp only [P, hvx_eq, huy_eq, 𝔺, 𝕄, 𝔹]
          split_ifs <;> omega
        have h2 : Q.val.count ex ≤ 1 := 𝒹.1 Q.nodup ex
        omega
  ·
    have hR : vx = uy \/ vx = ey \/ uy = ey := by
      by_contra hR
      push Not at hR
      have hL' : ux = vy \/ ux = ex \/ vy = ex := by tauto
      rcases hL' with h | h | h
      · exact ao hv hux hex hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination bk + h)
      · exact ao hv hux hvy hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination bk + h)
      · exact ao hv hvy hux hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination bk + h)
    have hL' : ux = vy \/ ux = ex \/ vy = ex := by tauto
    rcases hL' with h1 | h1 | h1 <;> rcases hR with h2 | h2 | h2
    ·
      exfalso
      have h3 : x + y = 2 * w := by
        have := ad ae hε (by linear_combination hewx + hewy + h1 - h2 :
          2 * ε * (2 * w) = 2 * ε * (x + y))
        exact this.symm
      exact hxy (by have := aj ae hv hx hy hw h3; rw [this.1, this.2])
    ·
      right; right; right; right; left
      have ke : ux = ey + 2 * ε * (w - x) := by linear_combination -hewx + h2
      exact ⟨ke, by linear_combination -hewy - h1 + ke⟩
    ·
      right; right; right; right; right; left
      exact ⟨by linear_combination h1 + hewy + h2, h2⟩
    ·
      right; right; right; right; right; right; left
      exact ⟨h1, by linear_combination -h2 + hewx + h1⟩
    ·
      exfalso
      have h3 : w + y = 2 * x := by
        have := ad ae hε (by linear_combination hewx - hexy + h1 - h2 :
          2 * ε * (w + y) = 2 * ε * (2 * x))
        exact this
      exact hyw.symm (by have := aj ae hv hw hy hx h3; rw [this.1, this.2])
    ·
      right; right; left
      exact ⟨h1, h2⟩
    ·
      right; right; right; right; right; right; right
      have se : uy = ex + 2 * ε * (w - y) := by linear_combination -hewy + h1
      exact ⟨by linear_combination -hewx + h2 + se, se⟩
    ·
      right; right; right; left
      exact ⟨by linear_combination -hewx + h2, by linear_combination -hewy + h1⟩
    ·
      exfalso
      have h3 : w + x = 2 * y := by
        have := ad ae hε (by linear_combination hewy + hexy - h1 + h2 :
          2 * ε * (w + x) = 2 * ε * (2 * y))
        exact this
      exact hxw.symm (by have := aj ae hv hw hx hy h3; rw [this.1, this.2])
lemma bc {N : ℕ} (ae : N % 2 = 1) {A W : Fs (Zm N)}
    (hv : IsValidMod A) (hWA : W ⊆ A) (hW3 : 3 ≤ #W)
    {ε C : Zm N} (hε : ε = 1 \/ ε = -1)
    (hV : ∀ x ∈ W, 2 * ε * x + C ∈ A)
    {w : Zm N} (hwA : w ∈ A) (hwW : w ∉ W)
    (hwL : ∀ x ∈ W, ∃ u ∈ A, ∃ v ∈ A, 2 * (w - x) = u - v) :
    2 * ε * w + C ∈ A \/ ∀ x ∈ W, 4 * ε * x + C - 2 * ε * w ∈ A := by
  classical
  have dm : ∀ {x y ux vx uy vy : Zm N}, x ∈ W -> y ∈ W -> x ≠ y ->
      ux ∈ A -> vx ∈ A -> uy ∈ A -> vy ∈ A ->
      2 * ε * (w - x) = ux - vx -> 2 * ε * (w - y) = uy - vy ->
      (ux = 2 * ε * w + C /\ uy = 2 * ε * w + C) \/
      (ux = 2 * ε * y + C /\ uy = 2 * ε * x + C) \/
      (ux = 2 * ε * x + C /\ uy = 2 * ε * y + C) \/
      (ux = 2 * ε * (w - x + y) + C /\ uy = 2 * ε * (w - y + x) + C) \/
      (ux = 2 * ε * (w - x + y) + C /\ uy = 2 * ε * (2 * w - x) + C) \/
      (ux = 2 * ε * (2 * y - w) + C /\ uy = 2 * ε * y + C) \/
      (ux = 2 * ε * x + C /\ uy = 2 * ε * (2 * x - w) + C) \/
      (ux = 2 * ε * (2 * w - y) + C /\ uy = 2 * ε * (w - y + x) + C) := by
    intro x y ux vx uy vy hx hy hxy hux hvx huy hvy hewx hewy
    have hxw : x ≠ w := fun h => hwW (h ▸ hx)
    have hyw : y ≠ w := fun h => hwW (h ▸ hy)
    have acu := bw ae hv hε (hWA hx) (hWA hy) hwA
      (hV x hx) (hV y hy) hux hvx huy hvy hxy hxw hyw (by ring) hewx hewy
    rcases acu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; left; exact ⟨h1, h2⟩
    · right; right; left; exact ⟨h1, h2⟩
    · right; right; right; left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; right; right; right; left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; right; right; right; right; left; exact ⟨by linear_combination h1, h2⟩
    · right; right; right; right; right; right; left; exact ⟨h1, by linear_combination h2⟩
    · right; right; right; right; right; right; right; exact ⟨by linear_combination h1, by linear_combination h2⟩
  obtain ⟨a, haW⟩ := 𝒧.1 (by omega : 0 < #W)
  have hW2 : 2 ≤ #(W.erase a) := by rw [𝒣 haW]; omega
  obtain ⟨b, hbWa, c, hcWa, hbc⟩ := 𝒺.1 (by omega : 1 < #(W.erase a))
  have hbW : b ∈ W := (𝒜.1 hbWa).2
  have hcW : c ∈ W := (𝒜.1 hcWa).2
  have hab : a ≠ b := (𝒜.1 hbWa).1.symm
  have hac : a ≠ c := (𝒜.1 hcWa).1.symm
  have haw : a ≠ w := fun h => hwW (h ▸ haW)
  have hbw : b ≠ w := fun h => hwW (h ▸ hbW)
  have hcw : c ≠ w := fun h => hwW (h ▸ hcW)
  rcases cv hε (hwL a haW) with ⟨ua, hua, va, hva, hewa⟩
  rcases cv hε (hwL b hbW) with ⟨ub, hub, vb, hvb, hewb⟩
  rcases cv hε (hwL c hcW) with ⟨uc, huc, vc, hvc, hewc⟩
  by_cases hwin : ua = 2 * ε * w + C \/ ub = 2 * ε * w + C \/ uc = 2 * ε * w + C
  · left
    rcases hwin with h | h | h
    · exact h ▸ hua
    · exact h ▸ hub
    · exact h ▸ huc
  push Not at hwin
  rcases hwin with ⟨hua_ne_w, hub_ne_w, huc_ne_w⟩
  have bi : ∀ {p q r : Zm N}, p ∈ A -> q ∈ A -> r ∈ A -> p ≠ q ->
      p + q = 2 * r -> False := fun hp hq hr hpq heq =>
    hpq (by have := aj ae hv hp hq hr heq; rw [this.1, this.2])
  have gm : ∀ {p q r s : Zm N}, p ∈ A -> q ∈ A -> r ∈ A -> s ∈ A ->
      r ≠ s -> p ≠ r -> p ≠ s -> p + q = r + s -> False := fun hp hq hr hs hrs hpr hps heq => by
    rcases bg hv hp hq hr hs hrs heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpr h1
    · exact hps h1
  have fh : ∀ {p q up vp uq vq : Zm N}, p ∈ W -> q ∈ W -> p ≠ q ->
      up ∈ A -> vp ∈ A -> uq ∈ A -> vq ∈ A ->
      2 * ε * (w - p) = up - vp -> 2 * ε * (w - q) = uq - vq ->
      up = 2 * ε * p + C -> uq = 2 * ε * q + C ->
      ∀ x ∈ W, 4 * ε * x + C - 2 * ε * w ∈ A := by
    intro p q up vp uq vq hpW hqW hpq hup hvp huq hvq hewp hewq hup_eq huq_eq x hxW
    by_cases hxp : x = p
    · subst hxp
      have : 4 * ε * x + C - 2 * ε * w = vp := by linear_combination -hewp - hup_eq
      exact this ▸ hvp
    by_cases hxq : x = q
    · subst hxq
      have : 4 * ε * x + C - 2 * ε * w = vq := by linear_combination -hewq - huq_eq
      exact this ▸ hvq
    rcases cv hε (hwL x hxW) with ⟨ux, hux, vx, hvx, hewx⟩
    have hpx := dm hpW hxW (Ne.symm hxp) hup hvp hux hvx hewp hewx
    have hqx := dm hqW hxW (Ne.symm hxq) huq hvq hux hvx hewq hewx
    have hpw : p ≠ w := fun h => hwW (h ▸ hpW)
    have hqw : q ≠ w := fun h => hwW (h ▸ hqW)
    have hxw : x ≠ w := fun h => hwW (h ▸ hxW)
    have hux_p : ux = 2 * ε * x + C \/ ux = 2 * ε * (2 * p - w) + C := by
      rcases hpx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (ad ae hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (ad ae hε (by linear_combination h1 - hup_eq)) (Ne.symm hxp)
      · exact Or.inl h2
      · exfalso; exact bi hwA (hWA hxW) (hWA hpW) hxw.symm
          (ad ae hε (by linear_combination hup_eq - h1))
      · exfalso; exact bi hwA (hWA hxW) (hWA hpW) hxw.symm
          (ad ae hε (by linear_combination hup_eq - h1))
      · exfalso; exact bi (hWA hpW) hwA (hWA hxW) hpw
          (ad ae hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact bi (hWA hpW) (hWA hxW) hwA (Ne.symm hxp)
          (ad ae hε (by linear_combination h1 - hup_eq))
    have hux_q : ux = 2 * ε * x + C \/ ux = 2 * ε * (2 * q - w) + C := by
      rcases hqx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (ad ae hε (by linear_combination h1 - huq_eq)) hqw
      · exact absurd (ad ae hε (by linear_combination h1 - huq_eq)) (Ne.symm hxq)
      · exact Or.inl h2
      · exfalso; exact bi hwA (hWA hxW) (hWA hqW) hxw.symm
          (ad ae hε (by linear_combination huq_eq - h1))
      · exfalso; exact bi hwA (hWA hxW) (hWA hqW) hxw.symm
          (ad ae hε (by linear_combination huq_eq - h1))
      · exfalso; exact bi (hWA hqW) hwA (hWA hxW) hqw
          (ad ae hε (by linear_combination h1 - huq_eq))
      · exact Or.inr h2
      · exfalso; exact bi (hWA hqW) (hWA hxW) hwA (Ne.symm hxq)
          (ad ae hε (by linear_combination h1 - huq_eq))
    rcases hux_p with h1 | h1
    · have : 4 * ε * x + C - 2 * ε * w = vx := by linear_combination -hewx - h1
      exact this ▸ hvx
    · rcases hux_q with h2 | h2
      · have : 4 * ε * x + C - 2 * ε * w = vx := by linear_combination -hewx - h2
        exact this ▸ hvx
      · exfalso
        have adb : 2 * p = 2 * q := ad ae hε (by linear_combination h2 - h1)
        exact hpq (ak ae adb)
  have nb : ∀ {p q r up vp uq vq ur vr : Zm N},
      p ∈ W -> q ∈ W -> r ∈ W -> p ≠ q -> p ≠ r -> q ≠ r ->
      up ∈ A -> vp ∈ A -> uq ∈ A -> vq ∈ A -> ur ∈ A -> vr ∈ A ->
      2 * ε * (w - p) = up - vp -> 2 * ε * (w - q) = uq - vq -> 2 * ε * (w - r) = ur - vr ->
      up = 2 * ε * p + C -> uq ≠ 2 * ε * w + C -> ur ≠ 2 * ε * w + C ->
      uq = 2 * ε * q + C \/ ur = 2 * ε * r + C := by
    intro p q r up vp uq vq ur vr hpW hqW hrW hpq hpr hqr hup hvp huq hvq hur hvr
      hewp hewq hewr hup_eq huq_nw hur_nw
    have hpw : p ≠ w := fun h => hwW (h ▸ hpW)
    have hqw : q ≠ w := fun h => hwW (h ▸ hqW)
    have hrw : r ≠ w := fun h => hwW (h ▸ hrW)
    have hpq_c := dm hpW hqW hpq hup hvp huq hvq hewp hewq
    have hpr_c := dm hpW hrW hpr hup hvp hur hvr hewp hewr
    have hqr_c := dm hqW hrW hqr huq hvq hur hvr hewq hewr
    have dr : uq = 2 * ε * q + C \/ uq = 2 * ε * (2 * p - w) + C := by
      rcases hpq_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (ad ae hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (ad ae hε (by linear_combination h1 - hup_eq)) hpq
      · exact Or.inl h2
      · exfalso; exact bi hwA (hWA hqW) (hWA hpW) hqw.symm
          (ad ae hε (by linear_combination hup_eq - h1))
      · exfalso; exact bi hwA (hWA hqW) (hWA hpW) hqw.symm
          (ad ae hε (by linear_combination hup_eq - h1))
      · exfalso; exact bi (hWA hpW) hwA (hWA hqW) hpw
          (ad ae hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact bi (hWA hpW) (hWA hqW) hwA hpq
          (ad ae hε (by linear_combination h1 - hup_eq))
    have hur2 : ur = 2 * ε * r + C \/ ur = 2 * ε * (2 * p - w) + C := by
      rcases hpr_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (ad ae hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (ad ae hε (by linear_combination h1 - hup_eq)) hpr
      · exact Or.inl h2
      · exfalso; exact bi hwA (hWA hrW) (hWA hpW) hrw.symm
          (ad ae hε (by linear_combination hup_eq - h1))
      · exfalso; exact bi hwA (hWA hrW) (hWA hpW) hrw.symm
          (ad ae hε (by linear_combination hup_eq - h1))
      · exfalso; exact bi (hWA hpW) hwA (hWA hrW) hpw
          (ad ae hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact bi (hWA hpW) (hWA hrW) hwA hpr
          (ad ae hε (by linear_combination h1 - hup_eq))
    rcases dr with hq1 | hq1
    · exact Or.inl hq1
    rcases hur2 with hr1 | hr1
    · exact Or.inr hr1
    exfalso
    rcases hqr_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact huq_nw h1
    · exact bi (hWA hrW) hwA (hWA hpW) hrw
        (ad ae hε (by linear_combination hq1 - h1))
    · exact bi (hWA hqW) hwA (hWA hpW) hqw
        (ad ae hε (by linear_combination hq1 - h1))
    · have : 2 * q = 2 * r := ad ae hε (by linear_combination h1 - h2 + hr1 - hq1)
      exact hqr (ak ae this)
    · have : r = w := ad ae hε (by linear_combination hq1 - hr1 - h1 + h2)
      exact hrw this
    · have : 2 * p = 2 * r := ad ae hε (by linear_combination h1 - hq1)
      exact hpr (ak ae this)
    · exact bi (hWA hqW) hwA (hWA hpW) hqw
        (ad ae hε (by linear_combination hq1 - h1))
    · have : w = q := ad ae hε (by linear_combination hq1 - hr1 - h1 + h2)
      exact hqw this.symm
  by_cases ha_out : ua = 2 * ε * a + C
  · right
    rcases nb haW hbW hcW hab hac hbc hua hva hub hvb huc hvc hewa hewb hewc
      ha_out hub_ne_w huc_ne_w with hb_out | hc_out
    · exact fh haW hbW hab hua hva hub hvb hewa hewb ha_out hb_out
    · exact fh haW hcW hac hua hva huc hvc hewa hewc ha_out hc_out
  by_cases hb_out : ub = 2 * ε * b + C
  · right
    rcases nb hbW haW hcW hab.symm hbc hac hub hvb hua hva huc hvc hewb hewa hewc
      hb_out hua_ne_w huc_ne_w with ha_out' | hc_out
    · exact absurd ha_out' ha_out
    · exact fh hbW hcW hbc hub hvb huc hvc hewb hewc hb_out hc_out
  by_cases hc_out : uc = 2 * ε * c + C
  · right
    rcases nb hcW haW hbW hac.symm hbc.symm hab huc hvc hua hva hub hvb hewc hewa hewb
      hc_out hua_ne_w hub_ne_w with ha_out' | hb_out'
    · exact absurd ha_out' ha_out
    · exact absurd hb_out' hb_out
  exfalso
  have hab_c := dm haW hbW hab hua hva hub hvb hewa hewb
  have hac_c := dm haW hcW hac hua hva huc hvc hewa hewc
  have hua_b : ua = 2 * ε * b + C \/ ua = 2 * ε * (w - a + b) + C \/ ua = 2 * ε * (2 * w - b) + C := by
    rcases hab_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hua_ne_w
    · exact Or.inl h1
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hb_out
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inr h1)
  have hua_c : ua = 2 * ε * c + C \/ ua = 2 * ε * (w - a + c) + C \/ ua = 2 * ε * (2 * w - c) + C := by
    rcases hac_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hua_ne_w
    · exact Or.inl h1
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hc_out
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inr h1)
  rcases hua_b with h1 | h1 | h1 <;> rcases hua_c with h2 | h2 | h2
  · exact hbc (ad ae hε (by linear_combination h2 - h1))
  · exact gm (hWA haW) (hWA hbW) hwA (hWA hcW) hcw.symm haw hac
      (ad ae hε (by linear_combination h2 - h1))
  · exact bi (hWA hbW) (hWA hcW) hwA hbc
      (ad ae hε (by linear_combination h2 - h1))
  · exact gm (hWA haW) (hWA hcW) hwA (hWA hbW) hbw.symm haw hab
      (ad ae hε (by linear_combination h1 - h2))
  · exact hbc (ad ae hε (by linear_combination h2 - h1))
  · exact gm (hWA hbW) (hWA hcW) hwA (hWA haW) haw.symm hbw hab.symm
      (ad ae hε (by linear_combination h2 - h1))
  · exact bi (hWA hbW) (hWA hcW) hwA hbc
      (ad ae hε (by linear_combination h1 - h2))
  · exact gm (hWA hbW) (hWA hcW) hwA (hWA haW) haw.symm hbw hab.symm
      (ad ae hε (by linear_combination h1 - h2))
  · exact hbc (ad ae hε (by linear_combination h1 - h2))
lemma lh {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {x y w : Zm N} (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hLxy : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hLwx : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - x) = u - v)
    (hLwy : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - y) = u - v) :
    (∃ ε : Zm N, (ε = 1 \/ ε = -1) /\ ∃ C : Zm N,
      2 * ε * x + C ∈ A /\ 2 * ε * y + C ∈ A /\ 2 * ε * w + C ∈ A) \/
    (∃ p q r : Zm N, ({p, q, r} : Fs (Zm N)) = {x, y, w} /\
      p ≠ q /\ p ≠ r /\ q ≠ r /\
      ∃ ε : Zm N, (ε = 1 \/ ε = -1) /\ ∃ C : Zm N,
        2 * ε * q + C ∈ A /\ 2 * ε * r + C ∈ A /\
        4 * ε * q + C - 2 * ε * p ∈ A /\ 4 * ε * r + C - 2 * ε * p ∈ A) := by
  rcases hLxy with ⟨ex, hex, ey, hey, hexy⟩
  rcases hLwx with ⟨ux, hux, vx, hvx, hewx⟩
  rcases hLwy with ⟨uy, huy, vy, hvy, hewy⟩
  have acu := bw ae hv (Or.inl rfl) hx hy hw hex hey hux hvx huy hvy
    hxy hxw hyw (by linear_combination hexy) (by linear_combination hewx) (by linear_combination hewy)
  rcases acu with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  ·
    left; refine ⟨1, Or.inl rfl, ex - 2 * x, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * 1 * x + (ex - 2 * x)) ▸ hex
    · exact (by linear_combination hexy : ey = 2 * 1 * y + (ex - 2 * x)) ▸ hey
    · exact (by linear_combination h1 : ux = 2 * 1 * w + (ex - 2 * x)) ▸ hux
  ·
    left; refine ⟨-1, Or.inr rfl, ey + 2 * x, ?_, ?_, ?_⟩
    · exact (by ring : ey = 2 * (-1) * x + (ey + 2 * x)) ▸ hey
    · exact (by linear_combination -hexy : ex = 2 * (-1) * y + (ey + 2 * x)) ▸ hex
    · exact (by linear_combination hewx + h1 : vx = 2 * (-1) * w + (ey + 2 * x)) ▸ hvx
  ·
    right; refine ⟨w, x, y, by ext z; simp; tauto, hxw.symm, hyw.symm, hxy,
      1, Or.inl rfl, ex - 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * 1 * x + (ex - 2 * x)) ▸ hex
    · exact (by linear_combination hexy : ey = 2 * 1 * y + (ex - 2 * x)) ▸ hey
    · exact (by linear_combination hewx + h1 : vx = 4 * 1 * x + (ex - 2 * x) - 2 * 1 * w) ▸ hvx
    · exact (by linear_combination hewy + h2 + hexy : vy = 4 * 1 * y + (ex - 2 * x) - 2 * 1 * w) ▸ hvy
  ·
    right; refine ⟨w, x, y, by ext z; simp; tauto, hxw.symm, hyw.symm, hxy,
      -1, Or.inr rfl, ey + 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ey = 2 * (-1) * x + (ey + 2 * x)) ▸ hey
    · exact (by linear_combination -hexy : ex = 2 * (-1) * y + (ey + 2 * x)) ▸ hex
    · exact (by linear_combination h1 : ux = 4 * (-1) * x + (ey + 2 * x) - 2 * (-1) * w) ▸ hux
    · exact (by linear_combination h2 - hexy : uy = 4 * (-1) * y + (ey + 2 * x) - 2 * (-1) * w) ▸ huy
  ·
    right; refine ⟨y, w, x, by ext z; simp; tauto, hyw, hxy.symm, hxw.symm,
      1, Or.inl rfl, ey - 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h1 : ux = 2 * 1 * w + (ey - 2 * x)) ▸ hux
    · exact (by ring : ey = 2 * 1 * x + (ey - 2 * x)) ▸ hey
    · exact (by linear_combination h2 : uy = 4 * 1 * w + (ey - 2 * x) - 2 * 1 * y) ▸ huy
    · exact (by linear_combination -hexy : ex = 4 * 1 * x + (ey - 2 * x) - 2 * 1 * y) ▸ hex
  ·
    right; refine ⟨x, w, y, by ext z; simp; tauto, hxw, hxy, hyw.symm,
      -1, Or.inr rfl, ey + 2 * y, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h1 : ux = 2 * (-1) * w + (ey + 2 * y)) ▸ hux
    · exact (by ring : ey = 2 * (-1) * y + (ey + 2 * y)) ▸ hey
    · exact (by linear_combination h1 + hewx : vx = 4 * (-1) * w + (ey + 2 * y) - 2 * (-1) * x) ▸ hvx
    · exact (by linear_combination -hexy : ex = 4 * (-1) * y + (ey + 2 * y) - 2 * (-1) * x) ▸ hex
  ·
    right; refine ⟨y, x, w, by ext z; simp; tauto, hxy.symm, hyw, hxw,
      -1, Or.inr rfl, ex + 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * (-1) * x + (ex + 2 * x)) ▸ hex
    · exact (by linear_combination h2 : uy = 2 * (-1) * w + (ex + 2 * x)) ▸ huy
    · exact (by linear_combination hexy : ey = 4 * (-1) * x + (ex + 2 * x) - 2 * (-1) * y) ▸ hey
    · exact (by linear_combination h2 + hewy : vy = 4 * (-1) * w + (ex + 2 * x) - 2 * (-1) * y) ▸ hvy
  ·
    right; refine ⟨x, w, y, by ext z; simp; tauto, hxw, hxy, hyw.symm,
      1, Or.inl rfl, ex - 2 * y, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h2 : uy = 2 * 1 * w + (ex - 2 * y)) ▸ huy
    · exact (by ring : ex = 2 * 1 * y + (ex - 2 * y)) ▸ hex
    · exact (by linear_combination h1 : ux = 4 * 1 * w + (ex - 2 * y) - 2 * 1 * x) ▸ hux
    · exact (by linear_combination hexy : ey = 4 * 1 * y + (ex - 2 * y) - 2 * 1 * x) ▸ hey
lemma iw {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {p q r w ε C sp sq tp tq up : Zm N}
    (hε : ε = 1 \/ ε = -1)
    (hpA : p ∈ A) (hqA : q ∈ A) (hr : r ∈ A) (hw : w ∈ A)
    (hsp : sp ∈ A) (hsq : sq ∈ A) (htp : tp ∈ A) (htq : tq ∈ A) (hup : up ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpw : p ≠ w) (hqr : q ≠ r) (hqw : q ≠ w) (_hrw : r ≠ w)
    (hsp_e : sp = 2 * ε * p + C) (hsq_e : sq = 2 * ε * q + C)
    (htp_e : tp = 4 * ε * p + C - 2 * ε * r) (htq_e : tq = 4 * ε * q + C - 2 * ε * r)
    (hup_e : up = 2 * ε * w - 2 * ε * p + 2 * ε * q + C)
    (hd1 : 2 * ε * (w - q) = 2 * ε * (2 * (r - p)))
    (hd2 : 2 * ε * (r + 2 * w) = 2 * ε * (p + 2 * q)) : False := by
  have h1 : w - q = 2 * (r - p) := ad ae hε hd1
  have h2 : r + 2 * w = p + 2 * q := ad ae hε hd2
  have h5 : 5 * r = 5 * p := by linear_combination h2 - 2 * h1
  rcases hε with rfl | rfl
  · have qo : w - q = sp - tp := by linear_combination h1 - hsp_e + htp_e
    have wf : p - r = tq - up := by linear_combination h5 + 2 * h1 - htq_e + hup_e
    rcases ah ae hv hw hqA hsp htp hqw.symm qo with ⟨hw_sp, hq_tp⟩
    rcases ah ae hv hpA hr htq hup hpr wf with ⟨hp_tq, _⟩
    have h4r : 4 * r = p + q + w + sq := by
      linear_combination hq_tp + hp_tq - hw_sp + htp_e + htq_e - hsp_e - hsq_e
    have hsq_p : sq ≠ p := fun h =>
      hqr (ak ae (by linear_combination -h - hp_tq - htq_e + hsq_e))
    have hsq_q : sq ≠ q := fun h => by
      have h3 := aj ae hv hw hqA hpA
        (by linear_combination hw_sp + hsp_e - hsq_e + h : w + q = 2 * p)
      exact hqw (h3.2.trans h3.1.symm)
    have hsq_w : sq ≠ w := fun h =>
      hpq (ak ae (by linear_combination -hw_sp - hsp_e + hsq_e - h))
    exact ch hv hr hpA hqA hw hsq
      hpq hpw hsq_p.symm hqw hsq_q.symm hsq_w.symm h4r
  · have qo : w - q = tp - sp := by linear_combination h1 - htp_e + hsp_e
    have wf : p - r = up - tq := by linear_combination h5 + 2 * h1 - hup_e + htq_e
    rcases ah ae hv hw hqA htp hsp hqw.symm qo with ⟨_, hq_sp⟩
    rcases ah ae hv hpA hr hup htq hpr wf with ⟨_, hr_tq⟩
    have ei : sq + q = 2 * p := by linear_combination hsq_e - hq_sp - hsp_e
    have h := aj ae hv hsq hqA hpA ei
    exact hpq h.2.symm
lemma fy {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {a b r w : Zm N}
    (ha : a ∈ A) (hb : b ∈ A) (hr : r ∈ A) (hw : w ∈ A)
    (hab : a ≠ b) (har : a ≠ r) (haw : a ≠ w) (hbr : b ≠ r) (hbw : b ≠ w) (hrw : r ≠ w)
    {ε C : Zm N} (hε : ε = 1 \/ ε = -1)
    (hsa : 2 * ε * a + C ∈ A) (hsb : 2 * ε * b + C ∈ A)
    (hta : 4 * ε * a + C - 2 * ε * r ∈ A) (htb : 4 * ε * b + C - 2 * ε * r ∈ A)
    (hLwa : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - a) = u - v)
    (hLwb : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - b) = u - v)
    (hLwr : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - r) = u - v) :
    ∃ x y z : Zm N, ({x, y, z} : Fs (Zm N)) ⊆ {a, b, r, w} /\
      x ≠ y /\ x ≠ z /\ y ≠ z /\
      ∃ ε' : Zm N, (ε' = 1 \/ ε' = -1) /\ ∃ C' : Zm N,
        2 * ε' * x + C' ∈ A /\ 2 * ε' * y + C' ∈ A /\ 2 * ε' * z + C' ∈ A := by
  classical
  set sa := 2 * ε * a + C
  set sb := 2 * ε * b + C
  set ta := 4 * ε * a + C - 2 * ε * r
  set tb := 4 * ε * b + C - 2 * ε * r
  rcases cv hε hLwa with ⟨ua, hua, va, hva, hewa⟩
  rcases cv hε hLwb with ⟨ub, hub, vb, hvb, hewb⟩
  rcases cv hε hLwr with ⟨ur, hur, vr, hvr, hewr⟩
  have yf := bw ae hv hε ha hb hw hsa hsb hua hva hub hvb
    hab haw hbw (by ring) hewa hewb
  have my := bw ae hv hε hr ha hw hsa hta hur hvr hua hva
    har.symm hrw haw (by ring) hewr hewa
  have lo := bw ae hv hε hr hb hw hsb htb hur hvr hub hvb
    hbr.symm hrw hbw (by ring) hewr hewb
  have pj : ({a, b, w} : Fs (Zm N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [𝒦, 𝒥] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have pi : ({r, a, w} : Fs (Zm N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [𝒦, 𝒥] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have ph : ({r, b, w} : Fs (Zm N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [𝒦, 𝒥] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hεneg : -ε = 1 \/ -ε = -1 := by
    rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  rcases yf with ⟨h1, _⟩ | ⟨h1, _⟩ | yf'
  · refine ⟨a, b, w, pj, hab, haw, hbw, ε, hε, C, hsa, hsb, ?_⟩
    have : 2 * ε * w + C = ua := by linear_combination -h1
    rw [this]; exact hua
  · refine ⟨a, b, w, pj, hab, haw, hbw, -ε, hεneg, sb + 2 * ε * a, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * a + (sb + 2 * ε * a) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * (-ε) * b + (sb + 2 * ε * a) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * (-ε) * w + (sb + 2 * ε * a) = va := by linear_combination -hewa - h1
      rw [this]; exact hva
  rcases my with ⟨h1, _⟩ | ⟨h1, _⟩ | my'
  · refine ⟨r, a, w, pi, har.symm, hrw, haw, ε, hε, sa - 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * ε * r + (sa - 2 * ε * r) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * ε * a + (sa - 2 * ε * r) = ta := by ring
      rw [this]; exact hta
    · have : 2 * ε * w + (sa - 2 * ε * r) = ur := by linear_combination -h1
      rw [this]; exact hur
  · refine ⟨r, a, w, pi, har.symm, hrw, haw, -ε, hεneg, ta + 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * r + (ta + 2 * ε * r) = ta := by ring
      rw [this]; exact hta
    · have : 2 * (-ε) * a + (ta + 2 * ε * r) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * (-ε) * w + (ta + 2 * ε * r) = vr := by linear_combination -hewr - h1
      rw [this]; exact hvr
  rcases lo with ⟨h1, _⟩ | ⟨h1, _⟩ | lo'
  · refine ⟨r, b, w, ph, hbr.symm, hrw, hbw, ε, hε, sb - 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * ε * r + (sb - 2 * ε * r) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * ε * b + (sb - 2 * ε * r) = tb := by ring
      rw [this]; exact htb
    · have : 2 * ε * w + (sb - 2 * ε * r) = ur := by linear_combination -h1
      rw [this]; exact hur
  · refine ⟨r, b, w, ph, hbr.symm, hrw, hbw, -ε, hεneg, tb + 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * r + (tb + 2 * ε * r) = tb := by ring
      rw [this]; exact htb
    · have : 2 * (-ε) * b + (tb + 2 * ε * r) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * (-ε) * w + (tb + 2 * ε * r) = vr := by linear_combination -hewr - h1
      rw [this]; exact hvr
  exfalso
  have sx : ∀ {p q s : Zm N}, p ∈ A -> q ∈ A -> s ∈ A -> p ≠ q ->
      2 * ε * (p + q) = 2 * ε * (2 * s) -> False := fun hp hq hs hpq heq =>
    hpq (by have := aj ae hv hp hq hs (ad ae hε heq); rw [this.1, this.2])
  have ksid : ∀ {p q s t : Zm N}, p ∈ A -> q ∈ A -> s ∈ A -> t ∈ A ->
      s ≠ t -> p ≠ s -> p ≠ t -> 2 * ε * (p + q) = 2 * ε * (s + t) -> False :=
    fun hp hq hs ht hst hps hpt heq => by
      rcases bg hv hp hq hs ht hst (ad ae hε heq) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hps h1
      · exact hpt h1
  have ji : ∀ {x y z t : Zm N}, x ∈ A -> y ∈ A -> z ∈ A -> t ∈ A ->
      y ≠ z -> y ≠ t -> z ≠ t -> 2 * ε * (3 * x) = 2 * ε * (y + z + t) -> False :=
    fun hx hy hz ht hyz hyt hzt heq =>
      ao hv hx hx hy hz ht hyz hyt hzt
        (by have := ad ae hε heq; linear_combination this)
  have keq : ∀ {x y : Zm N}, x ≠ y -> 2 * ε * x = 2 * ε * y -> False :=
    fun hxy h => hxy (ad ae hε h)
  have acg : ∀ {x y : Zm N}, x ≠ y -> 4 * ε * x = 4 * ε * y -> False :=
    fun hxy h => hxy (ad ae hε (ak ae (by linear_combination h)))
  rcases yf' with ⟨hab1, ci⟩ | ⟨hab1, ci⟩ | ⟨hab1, ci⟩ | ⟨hab1, ci⟩ | ⟨hab1, ci⟩ | ⟨hab1, ci⟩
  ·
    have cf : ta - va = tb - vb := by linear_combination -hewa + hewb - hab1 + ci
    have act : ta ≠ va := fun h => hrw (ad ae hε (by linear_combination -hewa - hab1 - h))
    have hdi := ah ae hv hta hva htb hvb act cf
    exact hab (ak ae (ad ae hε (by linear_combination hdi.1)))
  ·
    rcases my' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩
    · exact ji ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
    · rcases lo' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb2 - ci))
      · exact keq hab (by linear_combination (hrb2 - ci))
      · exact acg hab (by linear_combination (hrb1 - hra1))
      · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb2 - ci))
      · exact ksid hr hw ha hb hab har.symm hbr.symm (by linear_combination (hra2 - hab1) + (hrb2 - ci))
      · exact keq hab (by linear_combination (hrb2 - ci))
    · exact ji ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · rcases lo' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb2 - ci))
      · exact keq hab (by linear_combination (hrb2 - ci))
      · exact ksid hr hw ha hb hab har.symm hbr.symm (by linear_combination (hra2 - hab1) + (hrb2 - ci))
      · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb2 - ci))
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq hab (by linear_combination (hrb2 - ci))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
  ·
    rcases my' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩
    · exact ji ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
    · rcases lo' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact iw ae hv hε ha hb hr hw hsa hsb hta htb hua
          hab har haw hbr hbw hrw rfl rfl rfl rfl (by linear_combination hab1)
          (by linear_combination hab1 - hra2) (by linear_combination hrb2 - ci)
      · exact keq haw.symm (by linear_combination (hrb2 - ci))
      · exact sx ha hb hr hab (by linear_combination - (hrb2 - ci))
      · exact sx hr hw hb hrw (by linear_combination (hra2 - hab1) + (hrb1 - hra1))
      · exact ji hw ha hb hr hab har hbr (by linear_combination (hrb2 - ci))
      · exact keq haw.symm (by linear_combination (hrb2 - ci))
    · exact ji ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · rcases lo' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq haw.symm (by linear_combination (hrb2 - ci))
      · exact sx ha hb hr hab (by linear_combination - (hrb2 - ci))
      · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb1 - hra1))
      · exact ji hw ha hb hr hab har hbr (by linear_combination (hrb2 - ci))
      · exact keq haw.symm (by linear_combination (hrb2 - ci))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
  ·
    rcases lo' with ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩
    · exact keq hbr.symm (by linear_combination (hrb2 - ci))
    · exact keq hbw (by linear_combination (hrb2 - ci))
    · exact acg hrw (by linear_combination (hrb2 - ci))
    · exact keq hbr.symm (by linear_combination (hrb2 - ci))
    · exact keq hrw.symm (by linear_combination (hrb2 - ci))
    · exact keq hbw (by linear_combination (hrb2 - ci))
  ·
    rcases my' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩
    · exact keq har.symm (by linear_combination (hra2 - hab1))
    · exact keq haw (by linear_combination (hra2 - hab1))
    · exact acg hrw (by linear_combination (hra2 - hab1))
    · exact keq har.symm (by linear_combination (hra2 - hab1))
    · exact keq hrw.symm (by linear_combination (hra2 - hab1))
    · exact keq haw (by linear_combination (hra2 - hab1))
  ·
    rcases lo' with ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨_, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨_, hrb2⟩
    · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb2 - ci))
    · exact keq hab (by linear_combination (hrb2 - ci))
    · rcases my' with ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩
      · exact iw ae hv hε hb ha hr hw hsb hsa htb hta hub
          hab.symm hbr hbw har haw hrw rfl rfl rfl rfl (by linear_combination ci)
          (by linear_combination ci - hrb2) (by linear_combination hra2 - hab1)
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
      · exact sx ha hb hr hab (by linear_combination - (hra2 - hab1))
      · exact sx hr hw ha hrw (by linear_combination (hrb2 - ci) - (hrb1 - hra1))
      · exact ji hw ha hb hr hab har hbr (by linear_combination (hra2 - hab1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
    · exact ji hb ha hr hw har haw hrw (by linear_combination - (hrb2 - ci))
    · rcases my' with ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
      · exact sx ha hb hr hab (by linear_combination - (hra2 - hab1))
      · exact ji ha hb hr hw hbr hbw hrw (by linear_combination (hrb1 - hra1))
      · exact ji hw ha hb hr hab har hbr (by linear_combination (hra2 - hab1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
    · exact keq hab (by linear_combination (hrb2 - ci))
lemma dz {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) :
    ∀ W : Fs (Zm N), W ⊆ A -> 3 ≤ #W ->
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) ->
      (∃ ε : Zm N, (ε = 1 \/ ε = -1) /\ ∃ C : Zm N, ∀ x ∈ W, 2 * ε * x + C ∈ A) \/
      (∃ p ∈ W, ∃ ε : Zm N, (ε = 1 \/ ε = -1) /\ ∃ C : Zm N,
        (∀ x ∈ W.erase p, 2 * ε * x + C ∈ A) /\
        (∀ x ∈ W.erase p, 4 * ε * x + C - 2 * ε * p ∈ A)) := by
  classical
  intro W
  induction dp : #W using 𝕇 generalizing W with
  | _ k ih =>
    intro hWA hk3 hWL
    by_cases hk3eq : k = 3
    ·
      obtain ⟨x, hxW⟩ := 𝒧.1 (by omega : 0 < #W)
      have hc2 : #(W.erase x) = 2 := by rw [𝒣 hxW, dp, hk3eq]
      obtain ⟨y, hyW1⟩ := 𝒧.1 (by omega : 0 < #(W.erase x))
      obtain ⟨w, hwy, hW1eq⟩ := ac hc2 hyW1
      have aab : W = {x, y, w} := by
        rw [← 𝓒 hxW, hW1eq]
      have hyW : y ∈ W := (𝒜.1 hyW1).2
      have hwW : w ∈ W := (𝒜.1 (by rw [hW1eq]; simp)).2
      have hxy : x ≠ y := (𝒜.1 hyW1).1.symm
      have hxw : x ≠ w := (𝒜.1 (by rw [hW1eq]; simp)).1.symm
      have hyw : y ≠ w := hwy.symm
      rcases lh ae hv (hWA hxW) (hWA hyW) (hWA hwW) hxy hxw hyw
        (hWL x hxW y hyW hxy) (hWL w hwW x hxW hxw.symm) (hWL w hwW y hyW hyw.symm) with
        ⟨ε, hε, C, h1, h2, h3⟩ | ⟨p, q, r, hset, hpq, hpr, hqr, ε, hε, C, hq, hr, htq, htr⟩
      · left; refine ⟨ε, hε, C, fun z hz => ?_⟩
        rw [aab] at hz; simp at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · right
        have xo : W = {p, q, r} := by rw [aab, hset]
        refine ⟨p, by rw [xo]; simp, ε, hε, C, ?_, ?_⟩
        · intro z hz; rw [xo] at hz
          have hz1 := 𝒜.1 hz
          simp at hz1
          rcases hz1.2 with rfl | rfl | rfl
          · exact absurd rfl hz1.1
          · exact hq
          · exact hr
        · intro z hz; rw [xo] at hz
          have hz1 := 𝒜.1 hz
          simp at hz1
          rcases hz1.2 with rfl | rfl | rfl
          · exact absurd rfl hz1.1
          · exact htq
          · exact htr
    ·
      obtain ⟨w, hwW⟩ := 𝒧.1 (by omega : 0 < #W)
      let W1 := W.erase w
      have so : #W1 = k - 1 := by rw [𝒣 hwW, dp]
      have xq : W1 ⊆ A := (𝒯 w W).trans hWA
      have hW1L : ∀ x ∈ W1, ∀ y ∈ W1, x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v :=
        fun x hx y hy hxy => hWL x (𝒭 hx) y (𝒭 hy) hxy
      rcases ih (k - 1) (by omega) W1 so xq (by omega) hW1L with
        ⟨ε, hε, C, hV⟩ | ⟨p, hpW1, ε, hε, C, hV, hT⟩
      ·
        rcases bc ae hv xq (by omega) hε hV (hWA hwW)
          (𝓈 w W) (fun x hx => hWL w hwW x (𝒭 hx)
            (𝒜.1 hx).1.symm) with hwV | hwT
        · left; refine ⟨ε, hε, C, fun x hx => ?_⟩
          by_cases hxw : x = w
          · exact hxw ▸ hwV
          · exact hV x (𝒜.2 ⟨hxw, hx⟩)
        · right; refine ⟨w, hwW, ε, hε, C, hV, hwT⟩
      ·
        have hpW : p ∈ W := 𝒭 hpW1
        have hpw : p ≠ w := (𝒜.1 hpW1).1
        let W2 := W1.erase p
        have hW2card : #W2 = k - 2 := by rw [𝒣 hpW1, so]; omega
        by_cases hk4 : k = 4
        ·
          obtain ⟨a, ha2⟩ := 𝒧.1 (by omega : 0 < #W2)
          obtain ⟨b, hba, hW2eq⟩ := ac (by omega : #W2 = 2) ha2
          have hb2 : b ∈ W2 := by rw [hW2eq]; simp
          have haW1 : a ∈ W1 := 𝒭 ha2
          have hbW1 : b ∈ W1 := 𝒭 hb2
          have haW : a ∈ W := 𝒭 haW1
          have hbW : b ∈ W := 𝒭 hbW1
          have hap : a ≠ p := (𝒜.1 ha2).1
          have hbp : b ≠ p := (𝒜.1 hb2).1
          have haw : a ≠ w := (𝒜.1 haW1).1
          have hbw : b ≠ w := (𝒜.1 hbW1).1
          have aab : W = {a, b, p, w} := by
            have : W = insert w (insert p W2) := by
              rw [𝓒 hpW1, 𝓒 hwW]
            rw [this, hW2eq]; ext z; simp; tauto
          obtain ⟨x, y, z, be, hxy, hxz, hyz, ε', hε', C', hx', hy', hz'⟩ :=
            fy ae hv (hWA haW) (hWA hbW) (hWA hpW) (hWA hwW)
              hba.symm hap haw hbp hbw hpw hε (hV a ha2) (hV b hb2) (hT a ha2) (hT b hb2)
              (hWL w hwW a haW haw.symm) (hWL w hwW b hbW hbw.symm) (hWL w hwW p hpW hpw.symm)
          let T3 : Fs (Zm N) := {x, y, z}
          have oy : T3 ⊆ W := by rw [aab]; exact be
          have sr : #T3 = 3 := by simp [T3, 𝒳, hxy, hxz, hyz]
          have hRemcard : #(W \ T3) = 1 := by
            rw [𝔓, 𝔉.2 oy, dp, hk4, sr]
          obtain ⟨q, hqRem⟩ := 𝒧.1 (by omega : 0 < #(W \ T3))
          have hqW : q ∈ W := (𝓍.1 hqRem).1
          have acy : q ∉ T3 := (𝓍.1 hqRem).2
          have rk : W = insert q T3 := by
            symm; apply 𝒤
            · exact 𝓌 hqW oy
            · rw [𝒳 acy, sr, dp, hk4]
          have hT3V : ∀ u ∈ T3, 2 * ε' * u + C' ∈ A := by
            intro u hu; simp [T3] at hu; rcases hu with rfl | rfl | rfl <;> assumption
          rcases bc ae hv (oy.trans hWA) (by omega) hε' hT3V (hWA hqW)
            acy (fun u hu => hWL q hqW u (oy hu) (fun h => acy (h ▸ hu))) with hqV | hqT
          · left; refine ⟨ε', hε', C', fun u hu => ?_⟩
            rw [rk] at hu; rcases 𝒦.1 hu with rfl | hu
            · exact hqV
            · exact hT3V u hu
          · right; refine ⟨q, hqW, ε', hε', C', ?_, ?_⟩
            · intro u hu; have : u ∈ T3 := by
                have := 𝒜.1 hu; rw [rk] at this
                exact (𝒦.1 this.2).resolve_left this.1
              exact hT3V u this
            · intro u hu; have : u ∈ T3 := by
                have := 𝒜.1 hu; rw [rk] at this
                exact (𝒦.1 this.2).resolve_left this.1
              exact hqT u this
        ·
          have hW2A : W2 ⊆ A := (𝒯 p W1).trans xq
          rcases bc ae hv hW2A (by omega) hε hV (hWA hwW)
            (fun h => 𝓈 w W (𝒭 h))
            (fun x hx => hWL w hwW x (𝒭 (𝒭 hx))
              (𝒜.1 (𝒭 hx)).1.symm) with hwV | hwT
          ·
            let Wp := W.erase p
            have hWp_eq : Wp = insert w W2 := by
              ext x; simp only [Wp, W2, W1, 𝒜, 𝒦]
              by_cases hxw : x = w
              · subst hxw; simp [hpw.symm, hwW]
              · simp [hxw]
            have hWpV : ∀ x ∈ Wp, 2 * ε * x + C ∈ A := by
              intro x hx; rw [hWp_eq] at hx
              rcases 𝒦.1 hx with rfl | hx
              · exact hwV
              · exact hV x hx
            have aaa : 3 ≤ #Wp := by rw [𝒣 hpW, dp]; omega
            rcases bc ae hv ((𝒯 p W).trans hWA) aaa
              hε hWpV (hWA hpW) (𝓈 p W)
              (fun x hx => hWL p hpW x (𝒭 hx)
                (𝒜.1 hx).1.symm) with hpV | hpT
            · left; refine ⟨ε, hε, C, fun x hx => ?_⟩
              by_cases hxp : x = p
              · exact hxp ▸ hpV
              · exact hWpV x (𝒜.2 ⟨hxp, hx⟩)
            · right; exact ⟨p, hpW, ε, hε, C, hWpV, hpT⟩
          ·
            exfalso
            obtain ⟨x, hx2, y, hy2, hxy⟩ := 𝒺.1 (by omega : 1 < #W2)
            have h1 : (4 * ε * x + C - 2 * ε * p) - (4 * ε * x + C - 2 * ε * w) =
                (4 * ε * y + C - 2 * ε * p) - (4 * ε * y + C - 2 * ε * w) := by ring
            have hne : 4 * ε * x + C - 2 * ε * p ≠ 4 * ε * x + C - 2 * ε * w := fun h =>
              hpw (ad ae hε (by linear_combination -h))
            have hdi := ah ae hv (hT x hx2) (hwT x hx2) (hT y hy2) (hwT y hy2) hne h1
            exact hxy (ak ae (ad ae hε (by linear_combination hdi.1)))
lemma bq {N : ℕ} (ae : N % 2 = 1) {A W_V W_T : Fs (Zm N)}
    (hv : IsValidMod A) (hVA : W_V ⊆ A) (hTA : W_T ⊆ A)
    {p ε C : Zm N} (hpA : p ∈ A) (hpV : p ∉ W_V) (hε : ε = 1 \/ ε = -1) :
    Disjoint (W_V.image fun x => 2 * ε * x + C) (W_T.image fun y => 4 * ε * y + C - 2 * ε * p) := by
  rw [𝒠]
  intro g hg1 hg2
  rcases 𝒡.1 hg1 with ⟨x, hxV, rfl⟩
  rcases 𝒡.1 hg2 with ⟨y, hyT, heq⟩
  have ei : x + p = 2 * y := ad ae hε (by linear_combination -heq)
  have hxp : x ≠ p := fun h => hpV (h ▸ hxV)
  have h := aj ae hv (hVA hxV) hpA (hTA hyT) ei
  exact hxp (by rw [h.1, h.2])
lemma br {N : ℕ} (ae : N % 2 = 1)
    (A : Fs (Zm N)) (C : Zm N) :
    #(A.filter fun x => 3 * x = C) ≤ 3 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := A.filter fun x => 3 * x = C
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have vh : 3 * x0 = C := (𝒝.1 hx0).2
    let f : Zm N -> ℕ := fun x => (3 * (x - x0).val) / N
    have adx : 𝒼 f (S : Set (Zm N)) := by
      intro x hx y hy hxy
      have hx3 : 3 * (x - x0) = 0 := by
        have := (𝒝.1 hx).2; linear_combination this - vh
      have hy3 : 3 * (y - x0) = 0 := by
        have := (𝒝.1 hy).2; linear_combination this - vh
      have hdx : N ∣ 3 * (x - x0).val := by
        have il : ((3 * (x - x0).val : ℕ) : Zm N) = 0 := by
          push_cast; rw [𝓘]; exact hx3
        exact (𝓦 _ _).1 il
      have hdy : N ∣ 3 * (y - x0).val := by
        have il : ((3 * (y - x0).val : ℕ) : Zm N) = 0 := by
          push_cast; rw [𝓘]; exact hy3
        exact (𝓦 _ _).1 il
      have hmx : 3 * (x - x0).val = f x * N := (𝕝 hdx).symm
      have hmy : 3 * (y - x0).val = f y * N := (𝕝 hdy).symm
      have tg : (x - x0).val = (y - x0).val := by
        have : 3 * (x - x0).val = 3 * (y - x0).val := by rw [hmx, hmy, hxy]
        omega
      have be : x - x0 = y - x0 := 𝓠 N tg
      linear_combination be
    have adw : S.image f ⊆ 𝓁 3 := by
      intro k hk
      rcases 𝒡.1 hk with ⟨x, _, rfl⟩
      rw [𝓂]
      have hlt : (x - x0).val < N := 𝔋 _
      exact Nat.div_lt_of_lt_mul (by omega)
    calc #S = #(S.image f) := (𝒷 adx).symm
      _ ≤ #(𝓁 3) := 𝒱 adw
      _ = 3 := 𝔅 3
  · change #S ≤ 3; rw [𝕽.1 hne]; simp
lemma dg {N : ℕ} (ae : N % 2 = 1) {A W : Fs (Zm N)}
    (hv : IsValidMod A) (hWA : W ⊆ A) {C : Zm N}
    (hV : ∀ x ∈ W, 2 * (-1 : Zm N) * x + C ∈ A)
    {x : Zm N} (hxW : x ∈ W) (hsxW : 2 * (-1 : Zm N) * x + C ∈ W) :
    3 * x = C := by
  let y := 2 * (-1 : Zm N) * x + C
  let z := 2 * (-1 : Zm N) * y + C
  have hzA : z ∈ A := hV y hsxW
  have ei : y + z = 2 * x := by
    dsimp only [z, y]; ring
  have h := aj ae hv (hWA hsxW) hzA (hWA hxW) ei
  have hyx : 2 * (-1 : Zm N) * x + C = x := h.1
  linear_combination -hyx
lemma cu {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (c : Zm N) : IsValidMod (A.image (fun x => x + c)) := by
  classical
  have fl : 𝓙 (fun x : Zm N => x + c) := fun a b h => by linear_combination h
  intro m dx fe b hb
  rcases 𝒡.1 hb with ⟨a0, ha0, rfl⟩
  rw [𝒩 A fl, 𝓇 (fun _ _ _ _ h => fl h)] at dx
  rw [𝓇 (fun _ _ _ _ h => fl h), 𝓇 (fun _ _ _ _ h => fl h)] at fe
  have mh : ∑ a ∈ A, (m (a + c) : Zm N) * a = ∑ a ∈ A, a := by
    have h1 : ∑ a ∈ A, (m (a + c) : Zm N) * (a + c) =
        (∑ a ∈ A, (m (a + c) : Zm N) * a) + ((∑ a ∈ A, m (a + c) : ℕ) : Zm N) * c := by
      rw [𝔤, 𝕢, ← 𝒴]
      refine 𝒸 rfl fun a _ => by ring
    have h2 : ∑ a ∈ A, (a + c) = (∑ a ∈ A, a) + (#A : Zm N) * c := by
      rw [𝒴, 𝒵, nsmul_eq_mul]
    rw [h1, h2, dx] at fe
    linear_combination fe
  exact hv (fun a => m (a + c)) dx mh a0 ha0
lemma cs {N : ℕ} (ae : N % 2 = 1) {B : Fs (Zm N)}
    (lv : ∀ x ∈ B, 2 * x ∈ B) :
    ∀ t : ℕ, 1 ≤ t -> ∀ P0 : Ms (Zm N), (∀ x ∈ P0, x ∈ B) -> P0 ≠ 0 ->
      ∃ P : Ms (Zm N), (∀ x ∈ P, x ∈ B) /\ P.card = P0.card + t /\
        P.sum = P0.sum /\ ¬ P.Nodup := by
  classical
  have abe : ∀ y ∈ B, ∃ z ∈ B, 2 * z = y := by
    have zp : B.image (fun x => 2 * x) = B := by
      apply 𝒤
      · intro y hy; rcases 𝒡.1 hy with ⟨x, hx, rfl⟩; exact lv x hx
      · rw [𝒩 B (fn ae)]
    intro y hy
    rw [← zp] at hy
    exact 𝒡.1 hy
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    intro P0 hP0 hne
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨y, hyP0⟩ := 𝔭 hne
      obtain ⟨z, hzB, h2z⟩ := abe y (hP0 y hyP0)
      let P := z ::ₘ z ::ₘ (P0.erase y)
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | hx
        · exact hzB
        · exact hP0 x (𝔶 hx)
      · have h1 : (P0.erase y).card + 1 = P0.card := by
          rw [𝔴 hyP0, 𝕘]
          have : 0 < P0.card := 𝕍.2 hne
          omega
        simp [P]; omega
      · have h1 : y + (P0.erase y).sum = P0.sum := by
          rw [← 𝓵, 𝕅 hyP0]
        simp [P]; linear_combination h1 + h2z
      · intro hnd
        have jy := 𝒹.1 hnd z
        have h2 : 2 ≤ P.count z := by simp [P]
        omega
    · obtain ⟨P1, hP1B, rq, hP1s, _⟩ := ih (by omega) P0 hP0 hne
      have abv : P1 ≠ 0 := by
        intro h; rw [h] at rq; simp at rq; omega
      obtain ⟨y, hyP1⟩ := 𝔭 abv
      obtain ⟨z, hzB, h2z⟩ := abe y (hP1B y hyP1)
      let P := z ::ₘ z ::ₘ (P1.erase y)
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | hx
        · exact hzB
        · exact hP1B x (𝔶 hx)
      · have h1 : (P1.erase y).card + 1 = P1.card := by
          rw [𝔴 hyP1, 𝕘]
          have : 0 < P1.card := 𝕍.2 abv
          omega
        simp [P]; omega
      · have h1 : y + (P1.erase y).sum = P1.sum := by
          rw [← 𝓵, 𝕅 hyP1]
        simp [P]; linear_combination h1 + h2z + hP1s
      · intro hnd
        have jy := 𝒹.1 hnd z
        have h2 : 2 ≤ P.count z := by simp [P]
        omega
lemma hl {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn4 : 4 ≤ #A)
    (hU0 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0) :
    2 ^ #A ≤ N + 1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hAL : ∀ x ∈ A, ∀ y ∈ A, x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
    intro x hx y hy hxy
    by_contra hno
    have ig : (x, y) ∈ A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v :=
      𝒝.2 ⟨𝒨.2 ⟨hx, hy, hxy⟩, hno⟩
    have : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) :=
      𝒧.2 ⟨(x, y), ig⟩
    omega
  rcases dz ae hv A (𝓓 A) (by omega) hAL with
    ⟨ε, hε, C, hV⟩ | ⟨p, hpA, ε, hε, C, hV, hT⟩
  · rcases hε with rfl | rfl
    ·
      let B := A.image (fun x => x + C)
      have hBcard : #B = #A := 𝒩 A (fun a b h => by linear_combination h)
      have hvB : IsValidMod B := cu hv C
      have lv : ∀ x ∈ B, 2 * x ∈ B := by
        intro x hx
        rcases 𝒡.1 hx with ⟨a, haA, rfl⟩
        exact 𝒡.2 ⟨2 * 1 * a + C, hV a haA, by ring⟩
      have fl : 𝒼 (fun S : Fs (Zm N) => ∑ x ∈ S, x)
          ((B.powerset.erase ∅) : Set (Fs (Zm N))) := by
        intro S1 hS1 S2 hS2 bk
        rw [𝒿, 𝒜, 𝔍] at hS1 hS2
        by_cases hceq : #S1 = #S2
        · exact 𝔦 (af hvB S1.val
            (fun x hx => hS1.2 hx) S2 hS2.2 (by rw [𝓜, hceq])
            (by rw [az]; exact bk))
        · exfalso
          rcases lt_or_gt_of_ne hceq with hlt | hgt
          · have eu : S1.val ≠ 0 := by intro h; exact hS1.1 (𝕓.1 h)
            obtain ⟨P, hPB, hPc, hPs, pc⟩ := cs ae lv
              (#S2 - #S1) (by omega) S1.val (fun x hx => hS1.2 hx) eu
            have bo := af hvB P hPB S2 hS2.2
              (by rw [hPc, 𝓜]; omega)
              (by rw [hPs, az]; exact bk)
            exact pc (bo ▸ S2.nodup)
          · have dc : S2.val ≠ 0 := by intro h; exact hS2.1 (𝕓.1 h)
            obtain ⟨P, hPB, hPc, hPs, pc⟩ := cs ae lv
              (#S1 - #S2) (by omega) S2.val (fun x hx => hS2.2 hx) dc
            have bo := af hvB P hPB S1 hS1.2
              (by rw [hPc, 𝓜]; omega)
              (by rw [hPs, az]; exact bk.symm)
            exact pc (bo ▸ S1.nodup)
      have hcard_er : #(B.powerset.erase ∅) = 2 ^ #A - 1 := by
        rw [𝒣 (𝔍.2 (𝖆 B)), 𝖉, hBcard]
      have hleN : #(B.powerset.erase ∅) ≤ N := by
        calc #(B.powerset.erase ∅)
            = #((B.powerset.erase ∅).image fun S => ∑ x ∈ S, x) :=
              (𝒷 fl).symm
          _ ≤ 𝔚 (Zm N) := 𝔁 _
          _ = N := 𝔲 N
      have we : 1 ≤ 2 ^ #A := Nat.one_le_two_pow
      omega
    ·
      exfalso
      have be : A ⊆ A.filter (fun x => 3 * x = C) := fun x hx =>
        𝒝.2 ⟨hx, dg ae hv (𝓓 A) hV hx (hV x hx)⟩
      have wo : #A ≤ 3 := le_trans (𝒱 be) (br ae A C)
      omega
  ·
    exfalso
    let W' := A.erase p
    let S := W'.image fun x => 2 * ε * x + C
    let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p
    have hdj := bq (C := C) ae hv (𝒯 p A) (𝒯 p A)
      hpA (𝓈 p A) hε
    have hSA : S ⊆ A := fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
    have hTA : T ⊆ A := fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
    have hSc : #S = #W' := 𝒩 W' (fun a b h =>
      ad ae hε (by linear_combination h))
    have hTc : #T = #W' := 𝒩 W' (fun a b h =>
      ak ae (ad ae hε (by linear_combination h)))
    have hle : #S + #T ≤ #A := by
      rw [← 𝒰 hdj]
      exact 𝒱 (𝒽 hSA hTA)
    have hW'c : #W' = #A - 1 := 𝒣 hpA
    omega
lemma fi {N : ℕ} (A : Fs (Zm N)) :
    ∀ S : Fs (Zm N), S ⊆ A ->
      ∃ W : Fs (Zm N), W ⊆ S /\
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) /\
        2 * #S ≤ 2 * #W + #(S.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  let isU : Zm N × Zm N -> Prop := fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  intro S
  induction hk : #(S.offDiag.filter isU) using 𝕇 generalizing S with
  | _ k ih =>
    intro hSA
    by_cases hk0 : k = 0
    · refine ⟨S, 𝓓 S, ?_, by omega⟩
      intro x hx y hy hxy
      by_contra hno
      have ig : (x, y) ∈ S.offDiag.filter isU :=
        𝒝.2 ⟨𝒨.2 ⟨hx, hy, hxy⟩, hno⟩
      have : 0 < #(S.offDiag.filter isU) := 𝒧.2 ⟨(x, y), ig⟩
      omega
    · obtain ⟨⟨x, y⟩, hxy_mem⟩ := 𝒧.1 (by omega : 0 < #(S.offDiag.filter isU))
      have ok := (𝒝.1 hxy_mem).1
      have hxyU := (𝒝.1 hxy_mem).2
      rcases 𝒨.1 ok with ⟨hxS, hyS, hxy⟩
      have yx : (y, x) ∈ S.offDiag.filter isU := by
        refine 𝒝.2 ⟨𝒨.2 ⟨hyS, hxS, hxy.symm⟩, ?_⟩
        rintro ⟨u, hu, v, hv, heq⟩
        exact hxyU ⟨v, hv, u, hu, by linear_combination -heq⟩
      let S' := S.erase x
      have be : S'.offDiag.filter isU ⊆ ((S.offDiag.filter isU).erase (x, y)).erase (y, x) := by
        intro p hp
        rcases 𝒝.1 hp with ⟨hpO, hpU⟩
        rcases 𝒨.1 hpO with ⟨h1, h2, hne⟩
        have h1ne : p.1 ≠ x := (𝒜.1 h1).1
        have h2ne : p.2 ≠ x := (𝒜.1 h2).1
        refine 𝒜.2 ⟨fun h => h2ne (congrArg Prod.snd h),
          𝒜.2 ⟨fun h => h1ne (congrArg Prod.fst h),
            𝒝.2 ⟨𝒨.2
              ⟨𝒭 h1, 𝒭 h2, hne⟩, hpU⟩⟩⟩
      have pr : (y, x) ≠ (x, y) := fun h => hxy (Prod.mk.inj h).1.symm
      have hcard_lt : #(S'.offDiag.filter isU) + 2 ≤ k := by
        have h1 := 𝒱 be
        rw [𝒣 (𝒜.2 ⟨pr, yx⟩), 𝒣 hxy_mem, hk] at h1
        have h2 : 2 ≤ k := by
          have : ({(x, y), (y, x)} : Fs (Zm N × Zm N)) ⊆ S.offDiag.filter isU := by
            intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
          have hc := 𝒱 this
          rw [𝒲 pr.symm, hk] at hc; exact hc
        omega
      obtain ⟨W, hWS', hWL, hWbound⟩ := ih #(S'.offDiag.filter isU) (by omega) S' rfl
        ((𝒯 x S).trans hSA)
      refine ⟨W, hWS'.trans (𝒯 x S), hWL, ?_⟩
      have hS'c : #S' + 1 = #S := by
        rw [𝒣 hxS]
        have : 1 ≤ #S := 𝒧.2 ⟨x, hxS⟩
        omega
      omega
lemma en {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hn7 : 7 ≤ #A)
    (hUpos : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v))
    (hUlt : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) < #A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q /\ (¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v) /\
      ∃ W' : Fs (Zm N), W' ⊆ A /\ p ∉ W' /\ q ∉ W' /\ 3 ≤ #W' /\ #A ≤ 2 * #W' + 1 /\
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) /\
        (∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) /\
                   (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let isL : Zm N -> Zm N -> Prop := fun x y => ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v
  let isU : Zm N × Zm N -> Prop := fun e => ¬ isL e.1 e.2
  let gj := A.offDiag.filter isU
  obtain ⟨⟨p, q⟩, hpq_mem⟩ := 𝒧.1 hUpos
  have wd := (𝒝.1 hpq_mem).1
  have jw : ¬ isL p q := (𝒝.1 hpq_mem).2
  rcases 𝒨.1 wd with ⟨hpA, hqA, hpq⟩
  have hqpU : ¬ isL q p := fun h => jw (bj h)
  let R := (A.erase p).erase q
  have hRcard : #R = #A - 2 := by
    rw [𝒣 (𝒜.2 ⟨hpq.symm, hqA⟩), 𝒣 hpA]; omega
  let Npq := R.filter fun x => isL x p /\ isL x q
  let Bad := R \ Npq
  have hNB : #Npq + #Bad = #R := by
    have be : Npq ⊆ R := 𝓧 _ _
    rw [𝔓, 𝔉.2 be]
    have := 𝒱 be; omega
  let E0 : Fs (Zm N × Zm N) := {(p, q), (q, p)}
  let E1a := Bad.image fun x => if isL x p then (x, q) else (x, p)
  let E1b := Bad.image fun x => if isL x p then (q, x) else (p, x)
  let E2 := Npq.offDiag.filter isU
  have hE0sub : E0 ⊆ gj := by
    intro e he; simp [E0] at he; rcases he with rfl | rfl
    · exact hpq_mem
    · exact 𝒝.2 ⟨𝒨.2 ⟨hqA, hpA, hpq.symm⟩, hqpU⟩
  have is : ∀ x ∈ Bad, x ∈ A /\ x ≠ p /\ x ≠ q /\ (¬ isL x p \/ ¬ isL x q) := by
    intro x hx
    rcases 𝓍.1 hx with ⟨hxR, hxN⟩
    have hxq : x ≠ q := (𝒜.1 hxR).1
    have hxp : x ≠ p := (𝒜.1 (𝒜.1 hxR).2).1
    have hxA : x ∈ A := (𝒜.1 (𝒜.1 hxR).2).2
    have ld : ¬ (isL x p /\ isL x q) := fun h => hxN (𝒝.2 ⟨hxR, h⟩)
    refine ⟨hxA, hxp, hxq, ?_⟩
    by_cases hp : isL x p
    · exact Or.inr (fun hq => ld ⟨hp, hq⟩)
    · exact Or.inl hp
  have aau : E1a ⊆ gj := by
    intro e he; rcases 𝒡.1 he with ⟨x, hx, rfl⟩
    rcases is x hx with ⟨hxA, hxp, hxq, hU⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL]
      exact 𝒝.2 ⟨𝒨.2 ⟨hxA, hqA, hxq⟩, hU.resolve_left (not_not.2 hxpL)⟩
    · rw [if_neg hxpL]
      exact 𝒝.2 ⟨𝒨.2 ⟨hxA, hpA, hxp⟩, hxpL⟩
  have aat : E1b ⊆ gj := by
    intro e he; rcases 𝒡.1 he with ⟨x, hx, rfl⟩
    rcases is x hx with ⟨hxA, hxp, hxq, hU⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL]
      exact 𝒝.2 ⟨𝒨.2 ⟨hqA, hxA, hxq.symm⟩,
        fun h => hU.resolve_left (not_not.2 hxpL) (bj h)⟩
    · rw [if_neg hxpL]
      exact 𝒝.2 ⟨𝒨.2 ⟨hpA, hxA, hxp.symm⟩,
        fun h => hxpL (bj h)⟩
  have hE2sub : E2 ⊆ gj := by
    intro e he; rcases 𝒝.1 he with ⟨heO, heU⟩
    rcases 𝒨.1 heO with ⟨h1, h2, hne⟩
    have abu : Npq ⊆ A := (𝓧 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))
    exact 𝒝.2 ⟨𝒨.2 ⟨abu h1, abu h2, hne⟩, heU⟩
  have hE0c : #E0 = 2 := 𝒲 (fun h => hpq (Prod.mk.inj h).1)
  have hE1ac : #E1a = #Bad := by
    apply 𝒷
    intro x _ y _ hxy
    by_cases hx : isL x p <;> by_cases hy : isL y p <;>
      simp [hx, hy] at hxy <;> first | exact hxy | exact hxy.1
  have hE1bc : #E1b = #Bad := by
    apply 𝒷
    intro x _ y _ hxy
    by_cases hx : isL x p <;> by_cases hy : isL y p <;>
      simp [hx, hy] at hxy <;> first | exact hxy | exact hxy.2
  have ww : Disjoint E0 E1a := by
    rw [𝒠]; intro e he0 he1
    rcases 𝒡.1 he1 with ⟨x, hx, rfl⟩
    rcases is x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL] at he0
      simp only [E0, 𝒦, 𝒥, Prod.mk.injEq] at he0
      rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxp h1
      · exact hxq h1
    · rw [if_neg hxpL] at he0
      simp only [E0, 𝒦, 𝒥, Prod.mk.injEq] at he0
      rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxp h1
      · exact hxq h1
  have wv : Disjoint E0 E1b := by
    rw [𝒠]; intro e he0 he1
    rcases 𝒡.1 he1 with ⟨x, hx, rfl⟩
    rcases is x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL] at he0
      simp only [E0, 𝒦, 𝒥, Prod.mk.injEq] at he0
      rcases he0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxq h2
      · exact hxp h2
    · rw [if_neg hxpL] at he0
      simp only [E0, 𝒦, 𝒥, Prod.mk.injEq] at he0
      rcases he0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxq h2
      · exact hxp h2
  have tl : Disjoint E1a E1b := by
    rw [𝒠]; intro e he1 he2
    rcases 𝒡.1 he1 with ⟨x, hx, rfl⟩
    rcases 𝒡.1 he2 with ⟨y, hy, heq⟩
    rcases is x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p <;> by_cases hypL : isL y p <;>
      simp [hxpL, hypL] at heq <;>
      first | exact hxp heq.1.symm | exact hxq heq.1.symm
  have gt : ∀ x ∈ Npq, x ≠ p /\ x ≠ q := fun x hx => by
    have hxR := (𝒝.1 hx).1
    exact ⟨(𝒜.1 (𝒜.1 hxR).2).1, (𝒜.1 hxR).1⟩
  have rc : Disjoint (E0 ∪ E1a ∪ E1b) E2 := by
    rw [𝒠]; intro e he1 he2
    rcases 𝒨.1 (𝒝.1 he2).1 with ⟨h1, h2, _⟩
    have uk := gt e.1 h1
    have aaw := gt e.2 h2
    rcases 𝒻.1 he1 with he1 | he1
    · rcases 𝒻.1 he1 with he0 | he1a
      · simp [E0] at he0; rcases he0 with rfl | rfl
        · exact uk.1 rfl
        · exact uk.2 rfl
      · rcases 𝒡.1 he1a with ⟨x, _, rfl⟩
        by_cases hxpL : isL x p
        · rw [if_pos hxpL] at aaw; exact aaw.2 rfl
        · rw [if_neg hxpL] at aaw; exact aaw.1 rfl
    · rcases 𝒡.1 he1 with ⟨x, _, rfl⟩
      by_cases hxpL : isL x p
      · rw [if_pos hxpL] at uk; exact uk.2 rfl
      · rw [if_neg hxpL] at uk; exact uk.1 rfl
  have hU_ge : 2 + 2 * #Bad + #E2 ≤ #gj := by
    have be : E0 ∪ E1a ∪ E1b ∪ E2 ⊆ gj := 𝒽 (𝒽 (𝒽 hE0sub aau) aat) hE2sub
    have hc := 𝒱 be
    rw [𝒰 rc, 𝒰 (𝖇.2 ⟨wv, tl⟩), 𝒰 ww, hE0c, hE1ac, hE1bc] at hc
    omega
  have bt : Npq ⊆ A :=
    (𝓧 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))
  obtain ⟨W', hW'sub, hW'L, hW'yu⟩ := fi A Npq bt
  refine ⟨p, hpA, q, hqA, hpq, jw, W', hW'sub.trans bt,
    fun h => (gt p (hW'sub h)).1 rfl,
    fun h => (gt q (hW'sub h)).2 rfl,
    ?_, ?_, hW'L, fun x hx => (𝒝.1 (hW'sub hx)).2⟩
  ·
    change #gj < #A at hUlt
    change 2 * #Npq ≤ 2 * #W' + #E2 at hW'yu
    omega
  ·
    change #gj < #A at hUlt
    change 2 * #Npq ≤ 2 * #W' + #E2 at hW'yu
    omega
lemma vertex_induced_unique_on_three {N : ℕ} (ae : N % 2 = 1) {A W : Fs (Zm N)}
    (hv : IsValidMod A) (hW3 : 3 ≤ #W)
    {ε1 C1 ε2 C2 : Zm N} (hε1 : ε1 = 1 \/ ε1 = -1) (hε2 : ε2 = 1 \/ ε2 = -1)
    (hV1 : ∀ x ∈ W, 2 * ε1 * x + C1 ∈ A) (hV2 : ∀ x ∈ W, 2 * ε2 * x + C2 ∈ A) :
    ε1 = ε2 /\ C1 = C2 := by
  obtain ⟨a, ha⟩ := 𝒧.1 (by omega : 0 < #W)
  have hc2 : 2 ≤ #(W.erase a) := by rw [𝒣 ha]; omega
  obtain ⟨b, hb1, c, hc1, hbc⟩ := 𝒺.1 (by omega : 1 < #(W.erase a))
  have hb : b ∈ W := (𝒜.1 hb1).2
  have hc : c ∈ W := (𝒜.1 hc1).2
  have hab : a ≠ b := (𝒜.1 hb1).1.symm
  have hac : a ≠ c := (𝒜.1 hc1).1.symm
  by_cases heq : ε1 = ε2
  · subst heq
    have cf : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * ε1 * a + C2) - (2 * ε1 * b + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (ad ae hε1 (by linear_combination h))
    have hdi := ah ae hv (hV1 a ha) (hV1 b hb) (hV2 a ha) (hV2 b hb) hne cf
    exact ⟨rfl, by linear_combination hdi.1⟩
  · exfalso
    have qs : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst qs
    have aek : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * (-ε1) * b + C2) - (2 * (-ε1) * a + C2) := by ring
    have eu : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (ad ae hε1 (by linear_combination h))
    have ov := ah ae hv (hV1 a ha) (hV1 b hb) (hV2 b hb) (hV2 a ha) eu aek
    have mr : (2 * ε1 * a + C1) - (2 * ε1 * c + C1) = (2 * (-ε1) * c + C2) - (2 * (-ε1) * a + C2) := by ring
    have dc : 2 * ε1 * a + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      hac (ad ae hε1 (by linear_combination h))
    have ou := ah ae hv (hV1 a ha) (hV1 c hc) (hV2 c hc) (hV2 a ha) dc mr
    exact hbc (ad ae hε1 (by linear_combination ov.1 - ou.1))
lemma cj {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {p a b : Zm N}
    (_hp : p ∈ A) (_ha : a ∈ A) (_hb : b ∈ A) (hpa : p ≠ a) (_hpb : p ≠ b) (hab : a ≠ b)
    {ε1 C1 ε2 C2 : Zm N} (hε1 : ε1 = 1 \/ ε1 = -1) (hε2 : ε2 = 1 \/ ε2 = -1)
    (hV1 : 2 * ε1 * a + C1 ∈ A /\ 2 * ε1 * b + C1 ∈ A)
    (hT1 : 4 * ε1 * a + C1 - 2 * ε1 * p ∈ A /\ 4 * ε1 * b + C1 - 2 * ε1 * p ∈ A)
    (hV2 : 2 * ε2 * p + C2 ∈ A /\ 2 * ε2 * a + C2 ∈ A /\ 2 * ε2 * b + C2 ∈ A) : False := by
  by_cases heq : ε1 = ε2
  · subst heq
    have cf : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * ε1 * a + C2) - (2 * ε1 * b + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (ad ae hε1 (by linear_combination h))
    have hdi := ah ae hv hV1.1 hV1.2 hV2.2.1 hV2.2.2 hne cf
    have hC : C1 = C2 := by linear_combination hdi.1
    subst hC
    have ei : (2 * ε1 * p + C1) + (4 * ε1 * a + C1 - 2 * ε1 * p) = 2 * (2 * ε1 * a + C1) := by ring
    have h := aj ae hv hV2.1 hT1.1 hV1.1 ei
    exact hpa (ad ae hε1 (by linear_combination h.1))
  · have qs : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst qs
    have cf : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * (-ε1) * b + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (ad ae hε1 (by linear_combination h))
    have hdi := ah ae hv hV1.1 hV1.2 hV2.2.2 hV2.2.1 hne cf
    have mr : (2 * ε1 * a + C1) - (4 * ε1 * a + C1 - 2 * ε1 * p) =
        (2 * (-ε1) * a + C2) - (2 * (-ε1) * p + C2) := by ring
    have dc : 2 * ε1 * a + C1 ≠ 4 * ε1 * a + C1 - 2 * ε1 * p := fun h =>
      hpa (ad ae hε1 (by linear_combination h))
    have ou := ah ae hv hV1.1 hT1.1 hV2.2.1 hV2.1 dc mr
    exact hab (ad ae hε1 (by linear_combination ou.1 - hdi.2))
lemma dn {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {p1 p2 c : Zm N}
    (hp1 : p1 ∈ A) (hp2 : p2 ∈ A) (hc : c ∈ A)
    (h12 : p1 ≠ p2) (h1c : p1 ≠ c) (h2c : p2 ≠ c)
    {ε1 C1 ε2 C2 : Zm N} (hε1 : ε1 = 1 \/ ε1 = -1) (hε2 : ε2 = 1 \/ ε2 = -1)
    (hV1 : 2 * ε1 * p2 + C1 ∈ A /\ 2 * ε1 * c + C1 ∈ A)
    (hT1 : 4 * ε1 * p2 + C1 - 2 * ε1 * p1 ∈ A /\ 4 * ε1 * c + C1 - 2 * ε1 * p1 ∈ A)
    (hV2 : 2 * ε2 * p1 + C2 ∈ A /\ 2 * ε2 * c + C2 ∈ A)
    (hT2 : 4 * ε2 * p1 + C2 - 2 * ε2 * p2 ∈ A /\ 4 * ε2 * c + C2 - 2 * ε2 * p2 ∈ A) : False := by
  by_cases heq : ε1 = ε2
  · subst heq
    have mo : (2 * ε1 * p2 + C1) - (2 * ε1 * c + C1) =
        (2 * ε1 * c + C2) - (4 * ε1 * c + C2 - 2 * ε1 * p2) := by ring
    have qx : 2 * ε1 * p2 + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      h2c (ad ae hε1 (by linear_combination h))
    have rd := ah ae hv hV1.1 hV1.2 hV2.2 hT2.2 qx mo
    have mq : (2 * ε1 * p2 + C1) - (4 * ε1 * p2 + C1 - 2 * ε1 * p1) =
        (4 * ε1 * p1 + C2 - 2 * ε1 * p2) - (2 * ε1 * p1 + C2) := by ring
    have qy : 2 * ε1 * p2 + C1 ≠ 4 * ε1 * p2 + C1 - 2 * ε1 * p1 := fun h =>
      h12 (ad ae hε1 (by linear_combination h))
    have re := ah ae hv hV1.1 hT1.1 hT2.1 hV2.1 qy mq
    have ei : c + p2 = 2 * p1 := ad ae hε1 (by linear_combination re.1 - rd.1)
    have h := aj ae hv hc hp2 hp1 ei
    exact h1c h.1.symm
  · have qs : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst qs
    have mo : (2 * ε1 * p2 + C1) - (2 * ε1 * c + C1) =
        (4 * (-ε1) * c + C2 - 2 * (-ε1) * p2) - (2 * (-ε1) * c + C2) := by ring
    have qx : 2 * ε1 * p2 + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      h2c (ad ae hε1 (by linear_combination h))
    have rd := ah ae hv hV1.1 hV1.2 hT2.2 hV2.2 qx mo
    have mq : (2 * ε1 * p2 + C1) - (4 * ε1 * p2 + C1 - 2 * ε1 * p1) =
        (2 * (-ε1) * p1 + C2) - (4 * (-ε1) * p1 + C2 - 2 * (-ε1) * p2) := by ring
    have qy : 2 * ε1 * p2 + C1 ≠ 4 * ε1 * p2 + C1 - 2 * ε1 * p1 := fun h =>
      h12 (ad ae hε1 (by linear_combination h))
    have re := ah ae hv hV1.1 hT1.1 hV2.1 hT2.1 qy mq
    have ei : p1 + p2 = 2 * c := ad ae hε1 (by linear_combination re.1 - rd.1)
    have h := aj ae hv hp1 hp2 hc ei
    exact h12 (by rw [h.1, h.2])
lemma cc {N : ℕ} (ae : N % 2 = 1) {A W' : Fs (Zm N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q : Zm N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (jw : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v)
    (hW'L : ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hW'pq : ∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) /\
                       (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) :
    ∃ p' q' : Zm N, ((p' = p /\ q' = q) \/ (p' = q /\ q' = p)) /\
      ∃ ε : Zm N, (ε = 1 \/ ε = -1) /\ ∃ C : Zm N,
        (∀ x ∈ insert q' W', 2 * ε * x + C ∈ A) /\
        (∀ x ∈ W', 4 * ε * x + C - 2 * ε * p' ∈ A) := by
  classical
  have hW'_vertex : ∃ ε : Zm N, (ε = 1 \/ ε = -1) /\ ∃ C : Zm N, ∀ x ∈ W', 2 * ε * x + C ∈ A := by
    rcases dz ae hv W' hW'A hW'3 hW'L with hV | ⟨r, hrW', ε, hε, C, hV, hT⟩
    · exact hV
    · exfalso
      let Wp := insert p W'
      let Wq := insert q W'
      have hWpL : ∀ x ∈ Wp, ∀ y ∈ Wp, x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
        intro x hx y hy hxy
        rcases 𝒦.1 hx with rfl | hx' <;> rcases 𝒦.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact bj (hW'pq y hy').1
        · exact (hW'pq x hx').1
        · exact hW'L x hx' y hy' hxy
      have hWqL : ∀ x ∈ Wq, ∀ y ∈ Wq, x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
        intro x hx y hy hxy
        rcases 𝒦.1 hx with rfl | hx' <;> rcases 𝒦.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact bj (hW'pq y hy').2
        · exact (hW'pq x hx').2
        · exact hW'L x hx' y hy' hxy
      have hWpc : 3 ≤ #Wp := by rw [𝒳 hpW]; omega
      have hWqc : 3 ≤ #Wq := by rw [𝒳 hqW]; omega
      obtain ⟨a, ha1, b, hb1, hab⟩ := 𝒺.1 (by
        rw [𝒣 hrW']; omega : 1 < #(W'.erase r))
      have haW' : a ∈ W' := (𝒜.1 ha1).2
      have hbW' : b ∈ W' := (𝒜.1 hb1).2
      have hra : r ≠ a := (𝒜.1 ha1).1.symm
      have hrb : r ≠ b := (𝒜.1 hb1).1.symm
      have oc : ∀ {z : Zm N}, z ∈ A -> z ∉ W' ->
          (∀ x ∈ insert z W', ∀ y ∈ insert z W', x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) ->
          ∃ ε' : Zm N, (ε' = 1 \/ ε' = -1) /\ ∃ C' : Zm N,
            (∀ x ∈ (insert z W').erase r, 2 * ε' * x + C' ∈ A) /\
            (∀ x ∈ (insert z W').erase r, 4 * ε' * x + C' - 2 * ε' * r ∈ A) := by
        intro z hzA hzW' hWzL
        have hWzc : 3 ≤ #(insert z W') := by rw [𝒳 hzW']; omega
        rcases dz ae hv (insert z W') (𝓌 hzA hW'A) hWzc hWzL with
          ⟨ε', hε', C', hV'⟩ | ⟨r', hr'W, ε', hε', C', hV', hT'⟩
        · exact absurd (cj ae hv (hW'A hrW') (hW'A haW') (hW'A hbW')
            hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
            ⟨hV' r (𝒬 hrW'), hV' a (𝒬 haW'),
             hV' b (𝒬 hbW')⟩) id
        · by_cases hrr' : r' = r
          · subst hrr'; exact ⟨ε', hε', C', hV', hT'⟩
          · exfalso
            by_cases hr'a : r' = a
            · subst r'
              exact dn ae hv (hW'A hrW') (hW'A haW') (hW'A hbW')
                hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
                ⟨hV' r (𝒜.2 ⟨hra, 𝒬 hrW'⟩),
                 hV' b (𝒜.2 ⟨hab.symm, 𝒬 hbW'⟩)⟩
                ⟨hT' r (𝒜.2 ⟨hra, 𝒬 hrW'⟩),
                 hT' b (𝒜.2 ⟨hab.symm, 𝒬 hbW'⟩)⟩
            by_cases hr'b : r' = b
            · subst r'
              exact dn ae hv (hW'A hrW') (hW'A hbW') (hW'A haW')
                hrb hra hab.symm hε hε' ⟨hV b hb1, hV a ha1⟩ ⟨hT b hb1, hT a ha1⟩
                ⟨hV' r (𝒜.2 ⟨hrb, 𝒬 hrW'⟩),
                 hV' a (𝒜.2 ⟨hab, 𝒬 haW'⟩)⟩
                ⟨hT' r (𝒜.2 ⟨hrb, 𝒬 hrW'⟩),
                 hT' a (𝒜.2 ⟨hab, 𝒬 haW'⟩)⟩
            exact cj ae hv (hW'A hrW') (hW'A haW') (hW'A hbW')
              hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
              ⟨hV' r (𝒜.2 ⟨Ne.symm hrr', 𝒬 hrW'⟩),
               hV' a (𝒜.2 ⟨Ne.symm hr'a, 𝒬 haW'⟩),
               hV' b (𝒜.2 ⟨Ne.symm hr'b, 𝒬 hbW'⟩)⟩
      obtain ⟨εp, hεp, Cp, hVp, hTp⟩ := oc hpA hpW hWpL
      obtain ⟨εq, hεq, Cq, hVq, hTq⟩ := oc hqA hqW hWqL
      have pe : ∀ {ε' C' : Zm N}, (ε' = 1 \/ ε' = -1) ->
          2 * ε' * a + C' ∈ A -> 2 * ε' * b + C' ∈ A ->
          4 * ε' * a + C' - 2 * ε' * r ∈ A -> 4 * ε' * b + C' - 2 * ε' * r ∈ A ->
          ε' = ε /\ C' = C := by
        intro ε' C' hε' ha' hb' hta' htb'
        by_cases he : ε' = ε
        · subst he
          have cf : (2 * ε' * a + C') - (2 * ε' * b + C') = (2 * ε' * a + C) - (2 * ε' * b + C) := by ring
          have hne : 2 * ε' * a + C' ≠ 2 * ε' * b + C' := fun h =>
            hab (ad ae hε' (by linear_combination h))
          have hdi := ah ae hv ha' hb' (hV a ha1) (hV b hb1) hne cf
          exact ⟨rfl, by linear_combination hdi.1⟩
        · exfalso
          have qs : ε' = -ε := by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | exact absurd rfl he | ring
          subst qs
          have cf : (2 * ε * a + C) - (2 * ε * b + C) = (2 * (-ε) * b + C') - (2 * (-ε) * a + C') := by ring
          have hne : 2 * ε * a + C ≠ 2 * ε * b + C := fun h =>
            hab (ad ae hε (by linear_combination h))
          have hdi := ah ae hv (hV a ha1) (hV b hb1) hb' ha' hne cf
          have mr : (2 * ε * a + C) - (4 * ε * a + C - 2 * ε * r) =
              (4 * (-ε) * a + C' - 2 * (-ε) * r) - (2 * (-ε) * a + C') := by ring
          have dc : 2 * ε * a + C ≠ 4 * ε * a + C - 2 * ε * r := fun h =>
            hra (ad ae hε (by linear_combination h))
          have ou := ah ae hv (hV a ha1) (hT a ha1) hta' ha' dc mr
          have ei : b + r = 2 * a := ad ae hε (by linear_combination hdi.2 - ou.2)
          have h := aj ae hv (hW'A hbW') (hW'A hrW') (hW'A haW') ei
          exact hab h.1.symm
      have abg := pe hεp
        (hVp a (𝒜.2 ⟨hra.symm, 𝒬 haW'⟩))
        (hVp b (𝒜.2 ⟨hrb.symm, 𝒬 hbW'⟩))
        (hTp a (𝒜.2 ⟨hra.symm, 𝒬 haW'⟩))
        (hTp b (𝒜.2 ⟨hrb.symm, 𝒬 hbW'⟩))
      have jl := pe hεq
        (hVq a (𝒜.2 ⟨hra.symm, 𝒬 haW'⟩))
        (hVq b (𝒜.2 ⟨hrb.symm, 𝒬 hbW'⟩))
        (hTq a (𝒜.2 ⟨hra.symm, 𝒬 haW'⟩))
        (hTq b (𝒜.2 ⟨hrb.symm, 𝒬 hbW'⟩))
      rw [abg.1, abg.2] at hVp
      rw [jl.1, jl.2] at hVq
      have hspA : 2 * ε * p + C ∈ A := hVp p (𝒜.2 ⟨fun h => hpW (h ▸ hrW'), 𝓻 p W'⟩)
      have hsqA : 2 * ε * q + C ∈ A := hVq q (𝒜.2 ⟨fun h => hqW (h ▸ hrW'), 𝓻 q W'⟩)
      rcases hε with rfl | rfl
      · exact jw ⟨2 * 1 * p + C, hspA, 2 * 1 * q + C, hsqA, by ring⟩
      · exact jw ⟨2 * (-1) * q + C, hsqA, 2 * (-1) * p + C, hspA, by ring⟩
  rcases hW'_vertex with ⟨ε, hε, C, hV⟩
  rcases bc ae hv hW'A hW'3 hε hV hpA hpW
      (fun x hx => bj (hW'pq x hx).1) with hpV | hpT
  · rcases bc ae hv hW'A hW'3 hε hV hqA hqW
        (fun x hx => bj (hW'pq x hx).2) with hqV | hqT
    · exfalso
      rcases hε with rfl | rfl
      · exact jw ⟨2 * 1 * p + C, hpV, 2 * 1 * q + C, hqV, by ring⟩
      · exact jw ⟨2 * (-1) * q + C, hqV, 2 * (-1) * p + C, hpV, by ring⟩
    · refine ⟨q, p, Or.inr ⟨rfl, rfl⟩, ε, hε, C, ?_, hqT⟩
      intro x hx; rcases 𝒦.1 hx with rfl | hx
      · exact hpV
      · exact hV x hx
  · rcases bc ae hv hW'A hW'3 hε hV hqA hqW
        (fun x hx => bj (hW'pq x hx).2) with hqV | hqT
    · refine ⟨p, q, Or.inl ⟨rfl, rfl⟩, ε, hε, C, ?_, hpT⟩
      intro x hx; rcases 𝒦.1 hx with rfl | hx
      · exact hqV
      · exact hV x hx
    · exfalso
      obtain ⟨x0, hx0⟩ := 𝒧.1 (by omega : 0 < #W')
      rcases hε with rfl | rfl
      · exact jw ⟨4 * 1 * x0 + C - 2 * 1 * q, hqT x0 hx0, 4 * 1 * x0 + C - 2 * 1 * p, hpT x0 hx0, by ring⟩
      · exact jw ⟨4 * (-1) * x0 + C - 2 * (-1) * p, hpT x0 hx0, 4 * (-1) * x0 + C - 2 * (-1) * q, hqT x0 hx0, by ring⟩
lemma du {N : ℕ} (ae : N % 2 = 1) {A W' : Fs (Zm N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q C : Zm N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hV : ∀ x ∈ insert q W', 2 * (-1 : Zm N) * x + C ∈ A)
    (hT : ∀ x ∈ W', 4 * (-1 : Zm N) * x + C - 2 * (-1 : Zm N) * p ∈ A)
    (htight : #A ≤ 2 * #W' + 1) : False := by
  classical
  let s : Zm N -> Zm N := fun x => C - 2 * x
  let t : Zm N -> Zm N := fun x => C + 2 * p - 4 * x
  let S := (insert q W').image s
  let T := W'.image t
  have pl : ∀ x, 2 * (-1 : Zm N) * x + C = s x := fun x => by dsimp [s]; ring
  have pg : ∀ x, 4 * (-1 : Zm N) * x + C - 2 * (-1 : Zm N) * p = t x := fun x => by dsimp [t]; ring
  have hsA : ∀ x ∈ insert q W', s x ∈ A := fun x hx => (pl x) ▸ hV x hx
  have htA : ∀ x ∈ W', t x ∈ A := fun x hx => (pg x) ▸ hT x hx
  have co : 𝓙 s := fun a b h =>
    ak ae (by dsimp [s] at h; linear_combination -h)
  have gq : 𝓙 t := fun a b h =>
    ak ae (ak ae (by dsimp [t] at h; linear_combination -h))
  have hdj : Disjoint S T := by
    have h := bq (C := C) ae hv (𝓌 hqA hW'A) hW'A hpA
      (fun h' => by rcases 𝒦.1 h' with rfl | h'; exact hpq rfl; exact hpW h') (Or.inr rfl)
    have eS : (insert q W').image (fun x => 2 * (-1 : Zm N) * x + C) = S := 𝔐 fun x _ => pl x
    have eT : W'.image (fun y => 4 * (-1 : Zm N) * y + C - 2 * (-1 : Zm N) * p) = T := 𝔐 fun x _ => pg x
    rw [eS, eT] at h; exact h
  have hSc : #S = #W' + 1 := by rw [𝒩 _ co, 𝒳 hqW]
  have hTc : #T = #W' := 𝒩 _ gq
  have rn : S ∪ T ⊆ A := 𝒽
    (fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hsA x hx)
    (fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact htA x hx)
  have ks : S ∪ T = A := 𝒤 rn
    (by rw [𝒰 hdj, hSc, hTc]; omega)
  have hW'_sub_T : W' ⊆ T := by
    intro x hxW'
    have aco : x ∈ S ∪ T := ks.symm ▸ hW'A hxW'
    rcases 𝒻.1 aco with hxS | hxT
    · exfalso
      rcases 𝒡.1 hxS with ⟨y, hy, hsy⟩
      by_cases hxy : x = y
      · subst hxy
        have ei : x + t x = 2 * p := by dsimp [s, t] at hsy ⊢; linear_combination hsy
        have h := aj ae hv (hW'A hxW') (htA x hxW') hpA ei
        exact hpW (h.1 ▸ hxW')
      · have ei : x + s x = 2 * y := by dsimp [s] at hsy ⊢; linear_combination hsy
        have hyA : y ∈ A := (𝓌 hqA hW'A) hy
        have h := aj ae hv (hW'A hxW') (hsA x (𝒬 hxW')) hyA ei
        exact hxy h.1
    · exact hxT
  have hW'eqT : W' = T := 𝒤 hW'_sub_T (by rw [hTc])
  have ol : ∀ x ∈ W', t x = x := by
    intro x hxW'
    have hxT : x ∈ T := hW'eqT ▸ hxW'
    rcases 𝒡.1 hxT with ⟨y, hyW', hty⟩
    by_cases hxy : x = y
    · subst hxy; exact hty
    · exfalso
      have heq : 2 * y + s x = x + s y + t x := by dsimp [s, t] at hty ⊢; linear_combination -hty
      have ve : x ≠ s y := fun h =>
        𝒠.1 hdj (𝓀 s (𝒬 hyW'))
          (h ▸ (hW'eqT ▸ hxW'))
      have th : s y ≠ t x := fun h =>
        𝒠.1 hdj (𝓀 s (𝒬 hyW'))
          (h ▸ 𝓀 t hxW')
      have vd : x ≠ t x := fun h => hxy (gq (hty.trans h)).symm
      exact ao hv (hW'A hyW') (hsA x (𝒬 hxW'))
        (hW'A hxW') (hsA y (𝒬 hyW')) (htA x hxW')
        ve vd th heq
  have hqS : q ∈ S := by
    have hqST : q ∈ S ∪ T := ks.symm ▸ hqA
    exact (𝒻.1 hqST).resolve_right (by rw [← hW'eqT]; exact hqW)
  have hq_sq : q = s q := by
    rcases 𝒡.1 hqS with ⟨y, hy, hsy⟩
    rcases 𝒦.1 hy with rfl | hyW'
    · exact hsy.symm
    · exfalso
      have ei : s q + t y = 2 * p := by dsimp [s, t] at hsy ⊢; linear_combination 2 * hsy
      have h := aj ae hv (hsA q (𝓻 q W')) (htA y hyW') hpA ei
      have zc := ol y hyW'
      rw [zc] at h
      exact hpW (h.2 ▸ hyW')
  have hpS : p ∈ S := by
    have hpST : p ∈ S ∪ T := ks.symm ▸ hpA
    exact (𝒻.1 hpST).resolve_right (by rw [← hW'eqT]; exact hpW)
  rcases 𝒡.1 hpS with ⟨x1, hx1_ins, hsx1⟩
  have sz' : x1 ∈ W' := by
    rcases 𝒦.1 hx1_ins with rfl | sz'
    · exact absurd (hq_sq.trans hsx1) hpq.symm
    · exact sz'
  obtain ⟨x2, hx2', x3, hx3', h23⟩ := 𝒺.1 (by
    rw [𝒣 sz']; omega : 1 < #(W'.erase x1))
  have zb' : x2 ∈ W' := (𝒜.1 hx2').2
  have za' : x3 ∈ W' := (𝒜.1 hx3').2
  have h12 : x1 ≠ x2 := (𝒜.1 hx2').1.symm
  have h13 : x1 ≠ x3 := (𝒜.1 hx3').1.symm
  have h1p : x1 ≠ p := fun h => hpW (h ▸ sz')
  have h2p : x2 ≠ p := fun h => hpW (h ▸ zb')
  have h3p : x3 ≠ p := fun h => hpW (h ▸ za')
  have hf1 := ol x1 sz'
  have hf2 := ol x2 zb'
  have hf3 := ol x3 za'
  have heq4 : 2 * s x2 + 2 * s x3 = x1 + x2 + x3 + p := by
    dsimp [s, t] at hf1 hf2 hf3 hsx1 ⊢
    linear_combination -hf1 + hf2 + hf3 + 3 * hsx1
  let P : Ms (Zm N) := {s x2, s x2, s x3, s x3}
  let Q : Fs (Zm N) := {x1, x2, x3, p}
  have hPA : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz
    rcases hz with rfl | rfl
    · exact hsA x2 (𝒬 zb')
    · exact hsA x3 (𝒬 za')
  have hQA : Q ⊆ A := by
    intro z hz; simp [Q] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hW'A sz'
    · exact hW'A zb'
    · exact hW'A za'
    · exact hpA
  have em : #Q = 4 := by
    simp [Q, 𝒳, h12, h13, h1p, h23, h2p, h3p]
  have fg : ∑ z ∈ Q, z = x1 + x2 + x3 + p := by
    simp [Q, 𝒾, h12, h13, h1p, h23, h2p, h3p]; ring
  have bo := af hv P hPA Q hQA (by rw [em]; simp [P])
    (by rw [fg]; simp [P]; linear_combination heq4)
  have jy : P.count (s x2) = Q.val.count (s x2) := by rw [bo]
  have h1 : 2 ≤ P.count (s x2) := by simp [P]
  have h2 : Q.val.count (s x2) ≤ 1 := 𝒹.1 Q.nodup (s x2)
  omega
lemma gh {α : Type*} [DecidableEq α]
    {W' : Fs α} {t : α -> α} (gq : 𝓙 t)
    {x0 : α} (hx0 : x0 ∈ W')
    (xb : ∀ x ∈ W', x ≠ x0 -> ∃ y ∈ W', t y = x)
    (kl : ∀ C : Fs α, C ⊆ W' -> C.Nonempty -> (∀ x ∈ C, t x ∈ C) -> False) :
    (∀ k < #W', t^[k] x0 ∈ W') /\
    t^[#W'] x0 ∉ W' /\
    𝒼 (fun k => t^[k] x0) (𝓁 #W' : Set ℕ) /\
    (𝓁 #W').image (fun k => t^[k] x0) = W' := by
  classical
  have dv : ∀ i j : ℕ, i < j -> (∀ k < j, t^[k] x0 ∈ W') -> t^[i] x0 = t^[j] x0 -> False := by
    intro i j hlt hkin hij_eq
    let C := (𝖏 i j).image (fun k => t^[k] x0)
    apply kl C
    · intro y hy; rcases 𝒡.1 hy with ⟨k, hk, rfl⟩
      exact hkin k (𝔏.1 hk).2
    · exact ⟨t^[i] x0, 𝒡.2 ⟨i, 𝔏.2 ⟨le_refl i, hlt⟩, rfl⟩⟩
    · intro y hy; rcases 𝒡.1 hy with ⟨k, hk, rfl⟩
      rcases 𝔏.1 hk with ⟨hik, hkj⟩
      by_cases hk1 : k + 1 = j
      · refine 𝒡.2 ⟨i, 𝔏.2 ⟨le_refl i, hlt⟩, ?_⟩
        rw [hij_eq, ← hk1, 𝓎]
      · refine 𝒡.2 ⟨k + 1, 𝔏.2 ⟨by omega, by omega⟩, ?_⟩
        rw [𝓎]
  have ot : ∃ k : ℕ, t^[k] x0 ∉ W' := by
    by_contra ri
    push Not at ri
    have be : (𝓁 (#W' + 1)).image (fun k => t^[k] x0) ⊆ W' := by
      intro y hy; rcases 𝒡.1 hy with ⟨k, _, rfl⟩; exact ri k
    have op : ¬ 𝒼 (fun k => t^[k] x0) (𝓁 (#W' + 1) : Set ℕ) := by
      intro fl
      have dp := 𝒱 be
      rw [𝒷 fl, 𝔅] at dp; omega
    rw [𝒼] at op
    push Not at op
    rcases op with ⟨i, _, j, _, hij_eq, hij_ne⟩
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact dv i j hlt (fun k _ => ri k) hij_eq
    · exact dv j i hlt (fun k _ => ri k) hij_eq.symm
  let m := Nat.find ot
  have or : t^[m] x0 ∉ W' := Nat.find_spec ot
  have si : ∀ k < m, t^[k] x0 ∈ W' := fun k hk => by
    by_contra h; exact Nat.find_min ot hk h
  have ads : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this] at or; exact or hx0
  have wm : 𝒼 (fun k => t^[k] x0) (𝓁 m : Set ℕ) := by
    intro i hi j hj hij_eq
    by_contra hij_ne
    rw [𝒿, 𝓂] at hi hj
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact dv i j hlt (fun k hk => si k (by omega)) hij_eq
    · exact dv j i hlt (fun k hk => si k (by omega)) hij_eq.symm
  let P := (𝓁 m).image (fun k => t^[k] x0)
  have qd : P ⊆ W' := fun y hy => by
    rcases 𝒡.1 hy with ⟨k, hk, rfl⟩; exact si k (𝓂.1 hk)
  have bl : P = W' := by
    by_contra hne
    let R := W' \ P
    have hRne : R.Nonempty := 𝕻.2 (fun h => hne (𝕮 qd h))
    have uf : R ⊆ R.image t := by
      intro x hxR
      rcases 𝓍.1 hxR with ⟨hxW', hxP⟩
      have hxx0 : x ≠ x0 := fun h => hxP (h ▸ 𝒡.2 ⟨0, 𝓂.2 ads, rfl⟩)
      rcases xb x hxW' hxx0 with ⟨y, hyW', hty⟩
      have hyP : y ∉ P := by
        intro hyP
        rcases 𝒡.1 hyP with ⟨k, hk, rfl⟩
        have hkm : k < m := 𝓂.1 hk
        by_cases hk1 : k + 1 = m
        · apply or
          rw [← hk1, 𝓎, hty]; exact hxW'
        · apply hxP
          refine 𝒡.2 ⟨k + 1, 𝓂.2 (by omega), ?_⟩
          rw [𝓎, hty]
      exact 𝒡.2 ⟨y, 𝓍.2 ⟨hyW', hyP⟩, hty⟩
    have xx : R.image t = R :=
      (𝒤 uf (by rw [𝒩 R gq])).symm
    exact kl R (𝕺) hRne (fun x hx => xx ▸ 𝓀 t hx)
  have bo : m = #W' := by
    rw [← bl, 𝒷 wm, 𝔅]
  rw [← bo]
  exact ⟨si, or, wm, bl⟩
lemma dt {N : ℕ} (ae : N % 2 = 1) {A W' : Fs (Zm N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q C : Zm N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hV : ∀ x ∈ insert q W', 2 * (1 : Zm N) * x + C ∈ A)
    (hT : ∀ x ∈ W', 4 * (1 : Zm N) * x + C - 2 * (1 : Zm N) * p ∈ A)
    (htight : #A ≤ 2 * #W' + 1) : False := by
  classical
  let s : Zm N -> Zm N := fun x => 2 * x + C
  let t : Zm N -> Zm N := fun x => 4 * x + C - 2 * p
  let S := (insert q W').image s
  let T := W'.image t
  have pl : ∀ x, 2 * (1 : Zm N) * x + C = s x := fun x => by dsimp [s]; ring
  have pg : ∀ x, 4 * (1 : Zm N) * x + C - 2 * (1 : Zm N) * p = t x := fun x => by dsimp [t]; ring
  have hsA : ∀ x ∈ insert q W', s x ∈ A := fun x hx => (pl x) ▸ hV x hx
  have htA : ∀ x ∈ W', t x ∈ A := fun x hx => (pg x) ▸ hT x hx
  have co : 𝓙 s := fun a b h =>
    ak ae (by dsimp [s] at h; linear_combination h)
  have gq : 𝓙 t := fun a b h =>
    ak ae (ak ae (by dsimp [t] at h; linear_combination h))
  have hdj : Disjoint S T := by
    have h := bq (C := C) ae hv (𝓌 hqA hW'A) hW'A hpA
      (fun h' => by rcases 𝒦.1 h' with rfl | h'; exact hpq rfl; exact hpW h') (Or.inl rfl)
    have eS : (insert q W').image (fun x => 2 * (1 : Zm N) * x + C) = S := 𝔐 fun x _ => pl x
    have eT : W'.image (fun y => 4 * (1 : Zm N) * y + C - 2 * (1 : Zm N) * p) = T := 𝔐 fun x _ => pg x
    rw [eS, eT] at h; exact h
  have hSc : #S = #W' + 1 := by rw [𝒩 _ co, 𝒳 hqW]
  have hTc : #T = #W' := 𝒩 _ gq
  have rn : S ∪ T ⊆ A := 𝒽
    (fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hsA x hx)
    (fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact htA x hx)
  have ks : S ∪ T = A := 𝒤 rn
    (by rw [𝒰 hdj, hSc, hTc]; omega)
  have hW'_no_sW : ∀ x ∈ W', ∀ y ∈ W', x ≠ s y := by
    intro x hxW' y hyW' hxy
    by_cases heq : x = y
    · subst heq
      obtain ⟨z, hzW', hzx⟩ := 𝓉 (by omega : 1 < #W') x
      have ei : x + s z = 2 * z := by dsimp [s] at hxy ⊢; linear_combination -hxy
      have h := aj ae hv (hW'A hxW') (hsA z (𝒬 hzW')) (hW'A hzW') ei
      exact hzx h.1.symm
    ·
      have hc1 : 1 ≤ #((W'.erase x).erase y) := by
        rw [𝒣 (𝒜.2 ⟨Ne.symm heq, hyW'⟩), 𝒣 hxW']; omega
      obtain ⟨z, hz'⟩ := 𝒧.1 (by omega : 0 < #((W'.erase x).erase y))
      have hzy : z ≠ y := (𝒜.1 hz').1
      have hzx : z ≠ x := (𝒜.1 (𝒜.1 hz').2).1
      have hzW' : z ∈ W' := (𝒜.1 (𝒜.1 hz').2).2
      have h21 : 2 * z + t x = s x + s z + t y := by
        dsimp [s, t] at hxy ⊢; linear_combination 2 * hxy
      have hsxz : s x ≠ s z := fun h => hzx (co h).symm
      have hsxty : s x ≠ t y := fun h =>
        𝒠.1 hdj (𝓀 s (𝒬 hxW'))
          (h ▸ 𝓀 t hyW')
      have hszty : s z ≠ t y := fun h =>
        𝒠.1 hdj (𝓀 s (𝒬 hzW'))
          (h ▸ 𝓀 t hyW')
      exact ao hv (hW'A hzW') (htA x hxW')
        (hsA x (𝒬 hxW')) (hsA z (𝒬 hzW'))
        (htA y hyW') hsxz hsxty hszty h21
  have hW'_in : ∀ x ∈ W', x = s q \/ x ∈ T := by
    intro x hxW'
    have aco : x ∈ S ∪ T := ks.symm ▸ hW'A hxW'
    rcases 𝒻.1 aco with hxS | hxT
    · rcases 𝒡.1 hxS with ⟨y, hy, hsy⟩
      rcases 𝒦.1 hy with rfl | hyW'
      · exact Or.inl hsy.symm
      · exact absurd hsy.symm (hW'_no_sW x hxW' y hyW')
    · exact Or.inr hxT
  have kl : ∀ K : Fs (Zm N), K ⊆ W' -> K.Nonempty -> (∀ x ∈ K, t x ∈ K) -> False := by
    intro K hKW' hKne hKt
    have abz : K.image t = K := 𝒤
        (fun y hy => by rcases 𝒡.1 hy with ⟨x, hx, rfl⟩; exact hKt x hx)
        (by rw [𝒩 K gq])
    have yj : K ⊆ T := by
      rw [← abz]; exact 𝔑 hKW'
    have ui : K.image s ⊆ S := 𝔑 (hKW'.trans (𝕷 q W'))
    have hdjK : Disjoint K (K.image s) := hdj.symm.mono yj ui
    have acv : ∑ x ∈ K, t x = ∑ x ∈ K, x := by
      conv_rhs => rw [← abz]
      rw [𝓇 (fun _ _ _ _ h => gq h)]
    have zd : ((2 * #K : ℕ) : Zm N) * p = ∑ x ∈ K ∪ K.image s, x := by
      rw [𝓡 hdjK, 𝓇 (fun _ _ _ _ h => co h)]
      have h1 : ∑ x ∈ K, (4 * x + C - 2 * p) = ∑ x ∈ K, x := acv
      have h2 : ∑ x ∈ K, (4 * x + C - 2 * p) =
          4 * (∑ x ∈ K, x) + (#K : Zm N) * C - (2 * (#K : Zm N)) * p := by
        rw [𝕃, 𝒴, ← 𝓮, 𝒵, 𝒵, nsmul_eq_mul, nsmul_eq_mul]
        ring
      have h3 : ∑ x ∈ K, s x = 2 * (∑ x ∈ K, x) + (#K : Zm N) * C := by
        dsimp [s]
        rw [𝒴, ← 𝓮, 𝒵, nsmul_eq_mul]
      rw [h3]
      push_cast
      linear_combination h2 - h1
    let P := 𝓱 (2 * #K) p
    let Q := K ∪ K.image s
    have hPA : ∀ z ∈ P, z ∈ A := fun z hz => by
      rw [𝔘] at hz; exact hz.2 ▸ hpA
    have hQA : Q ⊆ A := 𝒽 (hKW'.trans hW'A)
      (fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hsA x (𝒬 (hKW' hx)))
    have em : #Q = 2 * #K := by
      rw [𝒰 hdjK, 𝒩 K co]; omega
    have bo := af hv P hPA Q hQA
      (by rw [𝔔, em])
      (by rw [𝔗, nsmul_eq_mul, zd])
    have jy : P.count p = Q.val.count p := by rw [bo]
    have h1 : 2 ≤ P.count p := by
      rw [𝔇]
      have : 1 ≤ #K := 𝒧.2 hKne; omega
    have h2 : Q.val.count p ≤ 1 := 𝒹.1 Q.nodup p
    omega
  have acx' : s q ∈ W' := by
    by_contra ld
    have be : W' ⊆ T := fun x hx => (hW'_in x hx).resolve_left (fun h => ld (h ▸ hx))
    have heq : W' = T := 𝒤 be (by rw [hTc])
    exact kl W' (𝓓 W') (𝒧.1 (by omega))
      (fun x hx => heq.symm ▸ 𝓀 t hx)
  obtain ⟨hg_in, hg_out, hg_inj, hg_eq⟩ := gh gq acx'
    (fun x hx hne => by
      have hxT : x ∈ T := (hW'_in x hx).resolve_left hne
      exact 𝒡.1 hxT) kl
  set m := #W'
  let g : ℕ -> Zm N := fun k => t^[k] (s q)
  have kn : ∀ k, g (k + 1) = 4 * g k + C - 2 * p := fun k => by
    dsimp only [g]; rw [𝓎]
  have pn : p ∉ S := by
    intro hpS
    rcases 𝒡.1 hpS with ⟨y, hy, hsy⟩
    rcases 𝒦.1 hy with rfl | hyW'
    · exact hpW (hsy ▸ acx')
    · have ei : p + t y = 2 * y := by dsimp [s, t] at hsy ⊢; linear_combination hsy
      have h := aj ae hv hpA (htA y hyW') (hW'A hyW') ei
      exact hpW (h.1 ▸ hyW')
  have hpT : p ∈ T := (𝒻.1 (ks.symm ▸ hpA)).resolve_left pn
  have pp : p = g m := by
    rcases 𝒡.1 hpT with ⟨y, hyW', hty⟩
    rw [← hg_eq] at hyW'
    rcases 𝒡.1 hyW' with ⟨k, hk, rfl⟩
    have hkm : k < m := 𝓂.1 hk
    by_cases hkm1 : k + 1 = m
    · rw [← hty, ← hkm1]; dsimp only [g]; rw [𝓎]
    · exfalso; apply hpW
      rw [← hty]; have := hg_in (k + 1) (by omega)
      rwa [𝓎] at this
  have wb : q ∉ T := by
    intro hqT
    rcases 𝒡.1 hqT with ⟨y, hyW', hty⟩
    rw [← hg_eq] at hyW'
    rcases 𝒡.1 hyW' with ⟨k, hk, rfl⟩
    have hkm : k < m := 𝓂.1 hk
    by_cases hkm1 : k + 1 = m
    · apply hpq; rw [pp, ← hkm1]; dsimp only [g]; rw [𝓎]; exact hty
    · apply hqW; rw [← hty]; have := hg_in (k + 1) (by omega)
      rwa [𝓎] at this
  have hqS : q ∈ S := (𝒻.1 (ks.symm ▸ hqA)).resolve_right wb
  rcases 𝒡.1 hqS with ⟨yq, hyq, hsq_eq⟩
  have yz' : yq ∈ W' := by
    rcases 𝒦.1 hyq with hyq_eq | yz'
    · exfalso
      subst yq
      obtain ⟨x, hxW'⟩ := 𝒧.1 (by omega : 0 < #W')
      have ei : q + s x = 2 * x := by dsimp [s] at hsq_eq ⊢; linear_combination hsq_eq
      have h := aj ae hv hqA (hsA x (𝒬 hxW')) (hW'A hxW') ei
      exact hqW (h.1 ▸ hxW')
    · exact yz'
  rw [← hg_eq] at yz'
  rcases 𝒡.1 yz' with ⟨r, hr_rng, rfl⟩
  have hr_lt : r < m := 𝓂.1 hr_rng
  have nr : ∀ K : ℕ,
      ∑ i ∈ 𝓁 K, g (i + 1) =
        2 * (∑ i ∈ 𝓁 K, g i) + (∑ i ∈ 𝓁 K, s (g i)) - (2 * (K : Zm N)) * p := by
    intro K
    have h1 : ∀ i ∈ 𝓁 K, g (i + 1) = 2 * g i + s (g i) - 2 * p := fun i _ => by
      rw [kn]; dsimp [s]; ring
    rw [𝒸 rfl h1, 𝕃, 𝒴, ← 𝓮, 𝒵, 𝔅, nsmul_eq_mul]
    ring
  have mj : ∀ K : ℕ, (∑ i ∈ 𝓁 K, g (i + 1)) + g 0 = (∑ i ∈ 𝓁 K, g i) + g K := by
    intro K; induction K with
    | zero => simp
    | succ k ih => rw [𝓖, 𝓖]; linear_combination ih
  by_cases hr0 : r = 0
  ·
    subst hr0
    have mn : g 0 = 2 * q + C := rfl
    have jl' : q = 2 * g 0 + C := hsq_eq.symm
    have adu : g 1 = 4 * g 0 + C - 2 * p := kn 0
    have adt : g 2 = 4 * g 1 + C - 2 * p := kn 1
    have h21 : 2 * s (g 1) + s (g 1) = g 0 + g 1 + g 2 := by
      dsimp [s] at *; linear_combination -adt + adu - mn - 2 * jl'
    have h01 : g 0 ≠ g 1 := fun h => by
      have := hg_inj (𝓂.2 (by omega)) (𝓂.2 (by omega)) h; omega
    have h02 : g 0 ≠ g 2 := fun h => by
      have := hg_inj (𝓂.2 (by omega)) (𝓂.2 (by omega)) h; omega
    have h12 : g 1 ≠ g 2 := fun h => by
      have := hg_inj (𝓂.2 (by omega)) (𝓂.2 (by omega)) h; omega
    exact ao hv (hsA (g 1) (𝒬 (hg_in 1 (by omega))))
      (hsA (g 1) (𝒬 (hg_in 1 (by omega))))
      (hW'A (hg_in 0 (by omega))) (hW'A (hg_in 1 (by omega))) (hW'A (hg_in 2 (by omega)))
      h01 h02 h12 h21
  by_cases hrm1 : r = m - 1
  ·
    have adv' : g 0 ∈ W' := acx'
    have mh : ∑ a ∈ A, a = (∑ i ∈ 𝓁 m, g i) + (∑ i ∈ 𝓁 m, s (g i)) + p := by
      have hT_eq : T = insert p (W'.erase (g 0)) := by
        symm; apply 𝒤
        · refine 𝓌 hpT (fun x hx => ?_)
          exact (hW'_in x (𝒭 hx)).resolve_left (𝒜.1 hx).1
        · rw [𝒳 (fun h => hpW (𝒭 h)), 𝒣 adv', hTc]; omega
      have hS_eq : S = insert (g 0) (W'.image s) := 𝖀 s q W'
      have ra : g 0 ∉ W'.image s := by
        intro h; rcases 𝒡.1 h with ⟨y, hyW', hy⟩
        exact hW'_no_sW (g 0) adv' y hyW' hy.symm
      rw [← ks, 𝓡 hdj, hS_eq, hT_eq, 𝒾 ra, 𝒾 (fun h => hpW (𝒭 h))]
      have hW'sum : g 0 + ∑ x ∈ W'.erase (g 0), x = ∑ x ∈ W', x := 𝓨 W' (fun x => x) adv'
      have hW'g : ∑ x ∈ W', x = ∑ i ∈ 𝓁 m, g i := by
        rw [← hg_eq, 𝓇 (fun i hi j hj h => hg_inj hi hj h)]
      have hW'sg : ∑ x ∈ W'.image s, x = ∑ i ∈ 𝓁 m, s (g i) := by
        rw [𝓇 (fun _ _ _ _ h => co h), ← hg_eq, 𝓇 (fun i hi j hj h => hg_inj hi hj h)]
      linear_combination hW'sum + hW'g + hW'sg
    have hK := nr (m - 2)
    have hsh := mj (m - 2)
    have mi : ∑ i ∈ 𝓁 m, g i =
        (∑ i ∈ 𝓁 (m - 2), g i) + g (m - 2) + g (m - 1) := by
      have hm2 : m = (m - 2) + 1 + 1 := by omega
      conv_lhs => rw [hm2, 𝓖, 𝓖]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [h1]
    have ky : ∑ i ∈ 𝓁 m, s (g i) =
        (∑ i ∈ 𝓁 (m - 2), s (g i)) + s (g (m - 2)) + s (g (m - 1)) := by
      have hm2 : m = (m - 2) + 1 + 1 := by omega
      conv_lhs => rw [hm2, 𝓖, 𝓖]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [h1]
    have mn : g 0 = 2 * q + C := rfl
    have jl' : q = 2 * g (m - 1) + C := by rw [← hrm1]; exact hsq_eq.symm
    have zk : p = 4 * g (m - 1) + C - 2 * p := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [pp, hm1]
      exact kn (m - 1)
    have jr : 3 * g (m - 1) + 4 * g (m - 2) + ((2 * m - 6 : ℕ) : Zm N) * p = ∑ a ∈ A, a := by
      have aer : ((2 * m - 6 : ℕ) : Zm N) = 2 * ((m - 2 : ℕ) : Zm N) - 2 := by
        have h1 : 2 * m - 6 + 2 = 2 * (m - 2) := by omega
        have h2 := congrArg (𝓩 (R := Zm N)) h1
        push_cast at h2; linear_combination h2
      rw [aer, mh, mi, ky]
      dsimp [s] at hK jl' ⊢
      linear_combination hK - hsh + mn + 2 * jl' - zk
    let P : Ms (Zm N) := 𝓱 3 (g (m - 1)) + 𝓱 4 (g (m - 2)) + 𝓱 (2 * m - 6) p
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz
      simp only [P, 𝓗, 𝔘] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hW'A (hg_in (m - 1) (by omega))
      · exact hW'A (hg_in (m - 2) (by omega))
      · exact hpA
    have hAcard : #A = 2 * m + 1 := by
      rw [← ks, 𝒰 hdj, hSc, hTc]; omega
    have bo := af hv P hPA A (𝓓 A)
      (by simp only [P, 𝓪, 𝔔]; omega)
      (by simp only [P, 𝓭, 𝔗, nsmul_eq_mul]; push_cast; exact jr)
    have jy : P.count (g (m - 1)) = A.val.count (g (m - 1)) := by rw [bo]
    have h1 : 3 ≤ P.count (g (m - 1)) := by
      simp only [P, 𝔩, 𝔇]; omega
    have h2 : A.val.count (g (m - 1)) ≤ 1 := 𝒹.1 A.nodup _
    omega
  ·
    have hr1 : 1 ≤ r := by omega
    have hr2 : r + 1 < m := by omega
    let aba := (𝓁 (r + 2)).image g
    let aaz := (𝓁 (r + 2)).image (fun i => s (g i))
    have yk' : aba ⊆ W' := fun x hx => by
      rcases 𝒡.1 hx with ⟨i, hi, rfl⟩
      exact hg_in i (by have := 𝓂.1 hi; omega)
    have xt : aaz ⊆ S := fun x hx => by
      rcases 𝒡.1 hx with ⟨i, hi, rfl⟩
      exact 𝓀 s (𝒬 (hg_in i (by have := 𝓂.1 hi; omega)))
    have abo : Disjoint aba aaz := by
      rw [𝒠]; intro x hxG hxS
      rcases 𝒡.1 hxG with ⟨i, hi, rfl⟩
      rcases 𝒡.1 hxS with ⟨j, hj, hjeq⟩
      exact hW'_no_sW (g i) (hg_in i (by have := 𝓂.1 hi; omega))
        (g j) (hg_in j (by have := 𝓂.1 hj; omega)) hjeq.symm
    have ns : p ∉ aba ∪ aaz := by
      intro h; rcases 𝒻.1 h with hG | hS
      · exact hpW (yk' hG)
      · exact pn (xt hS)
    let Q := insert p (aba ∪ aaz)
    have hQA : Q ⊆ A := 𝓌 hpA (𝒽 (yk'.trans hW'A)
      (fun x hx => by rcases 𝒡.1 (xt hx) with ⟨y, hy, rfl⟩; exact hsA y hy))
    have yl : 𝒼 g (𝓁 (r + 2) : Set ℕ) :=
      hg_inj.mono (fun i hi => 𝓂.2 (by have := 𝓂.1 hi; omega))
    have abt : 𝒼 (fun i => s (g i)) (𝓁 (r + 2) : Set ℕ) :=
      fun i hi j hj h => yl hi hj (co h)
    have em : #Q = 2 * r + 5 := by
      rw [𝒳 ns, 𝒰 abo, 𝒷 yl, 𝒷 abt, 𝔅]
      omega
    have fg : ∑ x ∈ Q, x = p + (∑ i ∈ 𝓁 (r + 2), g i) + (∑ i ∈ 𝓁 (r + 2), s (g i)) := by
      rw [𝒾 ns, 𝓡 abo, 𝓇 (fun i hi j hj h => yl hi hj h), 𝓇 (fun i hi j hj h => abt hi hj h)]
      ring
    have hK := nr r
    have hsh := mj r
    have mi : ∑ i ∈ 𝓁 (r + 2), g i = (∑ i ∈ 𝓁 r, g i) + g r + g (r + 1) := by
      rw [𝓖, 𝓖]
    have ky : ∑ i ∈ 𝓁 (r + 2), s (g i) =
        (∑ i ∈ 𝓁 r, s (g i)) + s (g r) + s (g (r + 1)) := by
      rw [𝓖, 𝓖]
    have mn : g 0 = 2 * q + C := rfl
    have jl' : q = 2 * g r + C := hsq_eq.symm
    have hgr1 : g (r + 1) = 4 * g r + C - 2 * p := kn r
    have jr : 2 * g (r + 1) + 4 * g r + ((2 * r - 1 : ℕ) : Zm N) * p = ∑ x ∈ Q, x := by
      have il : ((2 * r - 1 : ℕ) : Zm N) = 2 * (r : Zm N) - 1 := by
        have h1 : 2 * r - 1 + 1 = 2 * r := by omega
        have h2 := congrArg (𝓩 (R := Zm N)) h1
        push_cast at h2; linear_combination h2
      rw [il, fg, mi, ky]
      dsimp [s] at hK jl' ⊢
      linear_combination hK - hsh + mn + 2 * jl' - hgr1
    let P : Ms (Zm N) := 𝓱 2 (g (r + 1)) + 𝓱 4 (g r) + 𝓱 (2 * r - 1) p
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz
      simp only [P, 𝓗, 𝔘] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hW'A (hg_in (r + 1) (by omega))
      · exact hW'A (hg_in r (by omega))
      · exact hpA
    have bo := af hv P hPA Q hQA
      (by simp only [P, 𝓪, 𝔔]; omega)
      (by simp only [P, 𝓭, 𝔗, nsmul_eq_mul]; push_cast; exact jr)
    have jy : P.count (g (r + 1)) = Q.val.count (g (r + 1)) := by rw [bo]
    have h1 : 2 ≤ P.count (g (r + 1)) := by
      simp only [P, 𝔩, 𝔇]; omega
    have h2 : Q.val.count (g (r + 1)) ≤ 1 := 𝒹.1 Q.nodup _
    omega
lemma jk {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn7 : 7 ≤ #A) :
    #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0 \/
    #A ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨p, hpA, q, hqA, hpq, jw, W', hW'A, hpW, hqW, hW'3, htight, hW'L, hW'pq⟩ :=
    en ae hn7 (𝔮 h.1) (Nat.lt_of_not_ge h.2)
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    cc ae hv hW'A hW'3 hpA hqA hpq hpW hqW jw hW'L hW'pq
  rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hε with rfl | rfl
    · exact dt ae hv hW'A hW'3 hpA hqA hpq hpW hqW hV hT htight
    · exact du ae hv hW'A hW'3 hpA hqA hpq hpW hqW hV hT htight
  · rcases hε with rfl | rfl
    · exact dt ae hv hW'A hW'3 hqA hpA hpq.symm hqW hpW hV hT htight
    · exact du ae hv hW'A hW'3 hqA hpA hpq.symm hqW hpW hV hT htight
lemma kb {N : ℕ} (ae : N % 2 = 1) (A : Fs (Zm N)) :
    Even #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  have : NeZero N := ⟨by omega⟩
  apply ce
  rintro ⟨a, b⟩ hp
  rcases 𝒝.1 hp with ⟨hpO, hUa⟩
  rcases 𝒨.1 hpO with ⟨h1, h2, hne⟩
  refine ⟨𝒝.2 ⟨𝒨.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
  · rintro ⟨u, hu, v, hv', heq⟩
    exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
  · intro h; exact hne (Prod.mk.inj h).1.symm
lemma yt {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn : #A = 7) : 2 ^ 7 ≤ N + 1 := by
  rcases jk ae hv (by omega) with hU0 | hUge
  · have := hl ae hv (by omega) hU0
    rwa [hn] at this
  · rcases kb ae A with ⟨U, hUe⟩
    exact gv ae hv hn (by omega)
lemma da {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn : #A = 8)
    (h43 : 43 ≤ 4 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) /\
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 /\
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b /\ b ≠ c0 /\ d ≠ a0)) :
    2 ^ 8 ≤ N + 1 := by
  have h1 := self_multiset_repr A
  have h2 := add_multiset_repr h1 h1
  have h3 := add_multiset_repr h2 h1
  have h4 := add_multiset_repr h3 h1
  have hc := complement_inter_le ae hv (by omega : 4 + 4 = #A) h4 h4
  have hs4 := card_sum4_bound ae hv (by omega)
  have h82 : 𝓑 8 2 = 28 := by decide
  have h83 : 𝓑 8 3 = 56 := by decide
  have h84 : 𝓑 8 4 = 70 := by decide
  rw [hn, h84] at hc
  rw [hn, h82, h83, h84] at hs4
  omega
lemma nk {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn : #A = 8)
    (hU8 : 8 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v))
    {v : Zm N} (hvA : v ∈ A)
    (hW0L : ∀ x ∈ A.erase v, ∀ y ∈ A.erase v, x ≠ y -> ∃ u ∈ A, ∃ v' ∈ A, 2 * (x - y) = u - v') :
    2 ^ 8 ≤ N + 1 := by
  classical
  let W0 := A.erase v
  have io : W0 ⊆ A := 𝒯 v A
  have hW0c : #W0 = 7 := by rw [𝒣 hvA, hn]
  let isL : Zm N -> Zm N -> Prop := fun x y => ∃ u ∈ A, ∃ v' ∈ A, 2 * (x - y) = u - v'
  let fw : Zm N × Zm N -> Prop := fun p =>
    ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 /\
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b /\ b ≠ c0 /\ d ≠ a0
  let li := A.offDiag.filter fun p => isL p.1 p.2 /\ ¬ fw p
  let gj := A.offDiag.filter fun p => ¬ isL p.1 p.2
  have hV1 : ∃ C : Zm N, ∀ x ∈ W0, 2 * x + C ∈ A := by
    rcases dz ae hv W0 io (by omega) hW0L with
      ⟨ε, hε, C, hV⟩ | ⟨p, hpW0, ε, hε, C, hV, hT⟩
    · rcases hε with rfl | rfl
      · refine ⟨C, fun x hx => ?_⟩
        have h := hV x hx
        have : 2 * (1 : Zm N) * x + C = 2 * x + C := by ring
        rwa [this] at h
      · exfalso
        let s : Zm N -> Zm N := fun x => 2 * (-1 : Zm N) * x + C
        have co : 𝓙 s := fun a b h =>
          ak ae (by dsimp [s] at h; linear_combination -h)
        let og := W0.filter fun x => s x ∈ W0
        have vt : og ⊆ W0.filter (fun x => 3 * x = C) := by
          intro x hx
          rcases 𝒝.1 hx with ⟨hxW0, gc⟩
          exact 𝒝.2 ⟨hxW0, dg ae hv io hV hxW0 gc⟩
        have wo : #og ≤ 3 :=
          le_trans (𝒱 vt) (br ae W0 C)
        have wh : #(W0 \ og) ≤ 1 := by
          rw [𝓴]
          intro a ha b hb
          rcases 𝓍.1 ha with ⟨haW0, haNot⟩
          rcases 𝓍.1 hb with ⟨hbW0, hbNot⟩
          have hsa_v : s a = v := by
            by_contra hne
            exact haNot (𝒝.2 ⟨haW0, 𝒜.2 ⟨hne, hV a haW0⟩⟩)
          have hsb_v : s b = v := by
            by_contra hne
            exact hbNot (𝒝.2 ⟨hbW0, 𝒜.2 ⟨hne, hV b hbW0⟩⟩)
          exact co (hsa_v.trans hsb_v.symm)
        have hsumc : #og + #(W0 \ og) = #W0 := by
          have be : og ⊆ W0 := 𝓧 _ _
          rw [𝔓, 𝔉.2 be]
          have := 𝒱 be; omega
        omega
    · exfalso
      let W' := W0.erase p
      let S := W'.image fun x => 2 * ε * x + C
      let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p
      have hdj := bq (C := C) ae hv ((𝒯 p W0).trans io)
        ((𝒯 p W0).trans io) (io hpW0) (𝓈 p W0) hε
      have hSA : S ⊆ A := fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
      have hTA : T ⊆ A := fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
      have hSc : #S = #W' := 𝒩 W' (fun a b h =>
        ad ae hε (by linear_combination h))
      have hTc : #T = #W' := 𝒩 W' (fun a b h =>
        ak ae (ad ae hε (by linear_combination h)))
      have hle : #S + #T ≤ #A := by
        rw [← 𝒰 hdj]
        exact 𝒱 (𝒽 hSA hTA)
      have hW'c : #W' = 6 := by rw [𝒣 hpW0, hW0c]
      omega
  rcases hV1 with ⟨C, hsA⟩
  let s : Zm N -> Zm N := fun x => 2 * x + C
  have co : 𝓙 s := fun a b h =>
    ak ae (by dsimp [s] at h; linear_combination h)
  have pk : ∀ x ∈ W0, s x ≠ x := by
    intro x hxW0 hfix
    obtain ⟨y, hyW0, hyx⟩ := 𝓉 (by omega : 1 < #W0) x
    have ei : x + s y = 2 * y := by dsimp [s] at hfix ⊢; linear_combination hfix
    have h := aj ae hv (io hxW0) (hsA y hyW0) (io hyW0) ei
    exact hyx h.1.symm
  have uj : #(W0.filter fun x => s (s x) = x) ≤ 2 := by
    have tj : -C ∉ W0 := fun h => pk (-C) h (by dsimp [s]; ring)
    let S2 := W0.filter fun x => s (s x) = x
    let S3 := insert (-C) S2
    have aak : S3 ⊆ S3.filter (fun x => 3 * x = -3 * C) := by
      intro x hx
      refine 𝒝.2 ⟨hx, ?_⟩
      rcases 𝒦.1 hx with rfl | hx2
      · ring
      · have h := (𝒝.1 hx2).2
        dsimp [s] at h; linear_combination h
    have wo : #S3 ≤ 3 :=
      le_trans (𝒱 aak) (br ae S3 (-3 * C))
    have qr : -C ∉ S2 := fun h => tj (𝒝.1 h).1
    rw [𝒳 qr] at wo
    change #S2 ≤ 2
    omega
  have oe : ∀ x ∈ W0, s x ∈ W0 -> s (s x) ∈ W0 -> (x, s x) ∈ li /\ (s x, x) ∈ li := by
    intro x hxW0 gc hssxW0
    have hne : x ≠ s x := (pk x hxW0).symm
    have eu : s x ≠ s (s x) := fun h => hne (co h)
    have dc : s (s x) ≠ s (s (s x)) := fun h => eu (co h)
    have hL1 : isL x (s x) := ⟨s x, hsA x hxW0, s (s x), hsA (s x) gc, by dsimp [s]; ring⟩
    have hL2 : isL (s x) x := ⟨s (s x), hsA (s x) gc, s x, hsA x hxW0, by dsimp [s]; ring⟩
    constructor
    · refine 𝒝.2 ⟨𝒨.2 ⟨io hxW0, io gc, hne⟩, hL1, ?_⟩
      rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, _, hda⟩
      have ov := ah ae hv (hsA x hxW0) (hsA (s x) gc) hc0 ha0 eu
        (by dsimp [s] at hca ⊢; linear_combination hca)
      have ou := ah ae hv (hsA (s x) gc) (hsA (s (s x)) hssxW0) hd hb dc
        (by rw [← ov.1, ← ov.2] at hdb; dsimp [s] at hdb ⊢; linear_combination hdb)
      exact hda (ou.1.symm.trans ov.2)
    · refine 𝒝.2 ⟨𝒨.2 ⟨io gc, io hxW0, hne.symm⟩, hL2, ?_⟩
      rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, hbc, _⟩
      have ov := ah ae hv (hsA (s x) gc) (hsA x hxW0) hc0 ha0 eu.symm
        (by dsimp [s] at hca ⊢; linear_combination hca)
      have ou := ah ae hv (hsA (s (s x)) hssxW0) (hsA (s x) gc) hd hb dc.symm
        (by rw [← ov.1, ← ov.2] at hdb; dsimp [s] at hdb ⊢; linear_combination hdb)
      exact hbc (ou.2.symm.trans ov.1)
  have gz : ∀ (S : Fs (Zm N)), S ⊆ W0 ->
      (∀ x ∈ S, s x ∈ W0 /\ s (s x) ∈ W0) ->
      2 * #S - 2 ≤ #((S.image fun x => (x, s x)) ∪ (S.image fun x => (s x, x))) /\
      ((S.image fun x => (x, s x)) ∪ (S.image fun x => (s x, x))) ⊆ li := by
    intro S hSW0 hSstep
    let D1 := S.image fun x => (x, s x)
    let D2 := S.image fun x => (s x, x)
    have hD1c : #D1 = #S := 𝒩 S (fun _ _ h => (Prod.mk.inj h).1)
    have hD2c : #D2 = #S := 𝒩 S (fun _ _ h => (Prod.mk.inj h).2)
    have hinter_le2 : #(D1 ∩ D2) ≤ 2 := by
      have wq : 𝒼 Prod.fst ((D1 ∩ D2 : Fs (Zm N × Zm N)) : Set (Zm N × Zm N)) := by
        intro p hp q hq hfst
        rw [𝒿] at hp hq
        have hp1 := (𝓅.1 hp).1
        have hq1 := (𝓅.1 hq).1
        rcases 𝒡.1 hp1 with ⟨x, _, rfl⟩
        rcases 𝒡.1 hq1 with ⟨y, _, rfl⟩
        dsimp at hfst; subst hfst; rfl
      have be : (D1 ∩ D2).image Prod.fst ⊆ W0.filter fun x => s (s x) = x := by
        intro x hx
        rcases 𝒡.1 hx with ⟨p, hp, rfl⟩
        rcases 𝓅.1 hp with ⟨hp1, hp2⟩
        rcases 𝒡.1 hp1 with ⟨a, haS, rfl⟩
        rcases 𝒡.1 hp2 with ⟨b, _, hbeq⟩
        have h1 : b = s a := (Prod.mk.inj hbeq).2
        have h2 : s b = a := (Prod.mk.inj hbeq).1
        exact 𝒝.2 ⟨hSW0 haS, h1 ▸ h2⟩
      rw [← 𝒷 wq]
      exact le_trans (𝒱 be) uj
    have hunion := 𝓫 D1 D2
    refine ⟨by change 2 * #S - 2 ≤ #(D1 ∪ D2); omega, 𝒽 ?_ ?_⟩
    · intro p hp; rcases 𝒡.1 hp with ⟨x, hx, rfl⟩
      exact (oe x (hSW0 hx) (hSstep x hx).1 (hSstep x hx).2).1
    · intro p hp; rcases 𝒡.1 hp with ⟨x, hx, rfl⟩
      exact (oe x (hSW0 hx) (hSstep x hx).1 (hSstep x hx).2).2
  by_cases hv_im : ∃ xv ∈ W0, s xv = v
  · rcases hv_im with ⟨xv, hxvW0, hsxv⟩
    let W1 := W0.erase xv
    have hW1c : #W1 = 6 := by rw [𝒣 hxvW0, hW0c]
    have hW1s : ∀ x ∈ W1, s x ∈ W0 := fun x hx =>
      𝒜.2 ⟨fun h => (𝒜.1 hx).1 (co (h.trans hsxv.symm)),
        hsA x (𝒭 hx)⟩
    let W2 := W1.filter fun x => s x ≠ xv
    have hW2c : 5 ≤ #W2 := by
      have wh : #(W1 \ W2) ≤ 1 := by
        rw [𝓴]
        intro a ha b hb
        rcases 𝓍.1 ha with ⟨ha1, ha2⟩
        rcases 𝓍.1 hb with ⟨hb1, hb2⟩
        have hsa : s a = xv := by by_contra h; exact ha2 (𝒝.2 ⟨ha1, h⟩)
        have hsb : s b = xv := by by_contra h; exact hb2 (𝒝.2 ⟨hb1, h⟩)
        exact co (hsa.trans hsb.symm)
      have be : W2 ⊆ W1 := 𝓧 _ _
      have hsumc : #W2 + #(W1 \ W2) = #W1 := by
        rw [𝔓, 𝔉.2 be]
        have := 𝒱 be; omega
      omega
    have aac : ∀ x ∈ W2, s x ∈ W0 /\ s (s x) ∈ W0 := fun x hx => by
      have hx1 : x ∈ W1 := (𝒝.1 hx).1
      have hne : s x ≠ xv := (𝒝.1 hx).2
      have gc : s x ∈ W0 := hW1s x hx1
      exact ⟨gc, 𝒜.2 ⟨fun h => hne (co (h.trans hsxv.symm)), hsA (s x) gc⟩⟩
    obtain ⟨hD12c, hD12sub⟩ := gz W2
      ((𝓧 _ _).trans (𝒯 _ _)) aac
    have hDead8 : 8 ≤ #li := le_trans (by omega) (𝒱 hD12sub)
    by_cases hU10 : 10 ≤ #gj
    · exact da ae hv hn (by change 43 ≤ 4 * #gj + #li; omega)
    ·
      have hUeq8 : #gj = 8 := by
        rcases kb ae A with ⟨U, hUe⟩
        change #gj = U + U at hUe
        change 8 ≤ #gj at hU8
        omega
      let Uv := W0.filter fun u => ¬ isL v u
      have xr : gj = (Uv.image fun u => (v, u)) ∪ (Uv.image fun u => (u, v)) := by
        ext ⟨a, b⟩
        simp only [gj, Uv, 𝒝, 𝒨, 𝒻, 𝒡, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨haA, hbA, hab⟩, hUab⟩
          by_cases hav : a = v
          · subst hav
            left; exact ⟨b, ⟨𝒜.2 ⟨hab.symm, hbA⟩, hUab⟩, rfl, rfl⟩
          · by_cases hbv : b = v
            · subst hbv
              right; exact ⟨a, ⟨𝒜.2 ⟨hab, haA⟩, fun h => hUab (bj h)⟩, rfl, rfl⟩
            · exact absurd (hW0L a (𝒜.2 ⟨hav, haA⟩)
                b (𝒜.2 ⟨hbv, hbA⟩) hab) hUab
        · rintro (⟨u, ⟨huW0, hUvu⟩, rfl, rfl⟩ | ⟨u, ⟨huW0, hUvu⟩, rfl, rfl⟩)
          · exact ⟨⟨hvA, io huW0, (𝒜.1 huW0).1.symm⟩, hUvu⟩
          · exact ⟨⟨io huW0, hvA, (𝒜.1 huW0).1⟩, fun h => hUvu (bj h)⟩
      have aec : Disjoint (Uv.image fun u => (v, u)) (Uv.image fun u => (u, v)) := by
        rw [𝒠]; intro p hp1 hp2
        rcases 𝒡.1 hp1 with ⟨u1, hu1, rfl⟩
        rcases 𝒡.1 hp2 with ⟨u2, hu2, heq⟩
        exact (𝒜.1 (𝒝.1 hu2).1).1 (Prod.mk.inj heq).1
      have hUvc : #Uv = 4 := by
        have h1 : #gj = #Uv + #Uv := by
          rw [xr, 𝒰 aec, 𝒩 _ (fun _ _ h => (Prod.mk.inj h).2), 𝒩 _ (fun _ _ h => (Prod.mk.inj h).1)]
        omega
      let W3 := W1.filter fun w => s w ∈ Uv
      have hW3c : 3 ≤ #W3 := by
        have zo : W3.image s = Uv ∩ W1.image s := by
          ext u; simp only [W3, 𝒡, 𝒝, 𝓅]
          constructor
          · rintro ⟨w, ⟨hw1, vo⟩, rfl⟩; exact ⟨vo, w, hw1, rfl⟩
          · rintro ⟨huU, w, hw1, rfl⟩; exact ⟨w, ⟨hw1, huU⟩, rfl⟩
        have acw : Uv ∪ W1.image s ⊆ W0 := 𝒽 (𝓧 _ _)
          (fun u hu => by rcases 𝒡.1 hu with ⟨w, hw1, rfl⟩; exact hW1s w hw1)
        have hle7 : #(Uv ∪ W1.image s) ≤ 7 := by rw [← hW0c]; exact 𝒱 acw
        have hu1 := 𝓫 Uv (W1.image s)
        have hW1s_c : #(W1.image s) = 6 := by rw [𝒩 W1 co, hW1c]
        have hW3s_c : #(W3.image s) = #W3 := 𝒩 W3 co
        rw [← zo, hW3s_c] at hu1
        omega
      let D12 := (W2.image fun x => (x, s x)) ∪ (W2.image fun x => (s x, x))
      let D3 := W3.image fun w => (xv, w)
      let D4 := W3.image fun w => (w, xv)
      have aav : D3 ∪ D4 ⊆ li := by
        refine 𝒽 ?_ ?_
        · intro p hp; rcases 𝒡.1 hp with ⟨w, hw3, rfl⟩
          have hw1 : w ∈ W1 := (𝒝.1 hw3).1
          have qp : w ∈ W0 := 𝒭 hw1
          have hne : xv ≠ w := (𝒜.1 hw1).1.symm
          have vo : ¬ isL v (s w) := (𝒝.1 (𝒝.1 hw3).2).2
          have hL : isL xv w := ⟨v, hvA, s w, hsA w qp, by rw [← hsxv]; dsimp [s]; ring⟩
          refine 𝒝.2 ⟨𝒨.2 ⟨io hxvW0, io qp, hne⟩, hL, ?_⟩
          rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, _, _⟩
          have hvs : v ≠ s w := fun h => hne (co (hsxv.trans h))
          have hdi := ah ae hv hvA (hsA w qp) hc0 ha0 hvs
            (by rw [← hsxv] at *; dsimp [s] at hca ⊢; linear_combination hca)
          exact vo ⟨d, hd, b, hb, by rw [← hdi.1, ← hdi.2] at hdb; exact hdb⟩
        · intro p hp; rcases 𝒡.1 hp with ⟨w, hw3, rfl⟩
          have hw1 : w ∈ W1 := (𝒝.1 hw3).1
          have qp : w ∈ W0 := 𝒭 hw1
          have hne : w ≠ xv := (𝒜.1 hw1).1
          have vo : ¬ isL v (s w) := (𝒝.1 (𝒝.1 hw3).2).2
          have hL : isL w xv := ⟨s w, hsA w qp, v, hvA, by rw [← hsxv]; dsimp [s]; ring⟩
          refine 𝒝.2 ⟨𝒨.2 ⟨io qp, io hxvW0, hne⟩, hL, ?_⟩
          rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, _, _⟩
          have hvs : s w ≠ v := fun h => hne (co (h.trans hsxv.symm))
          have hdi := ah ae hv (hsA w qp) hvA hc0 ha0 hvs
            (by rw [← hsxv] at *; dsimp [s] at hca ⊢; linear_combination hca)
          exact vo (bj ⟨d, hd, b, hb, by rw [← hdi.1, ← hdi.2] at hdb; exact hdb⟩)
      have hdj34 : Disjoint D3 D4 := by
        rw [𝒠]; intro p hp3 hp4
        rcases 𝒡.1 hp3 with ⟨w1, _, rfl⟩
        rcases 𝒡.1 hp4 with ⟨w2, hw2, heq⟩
        exact (𝒜.1 (𝒝.1 hw2).1).1 (Prod.mk.inj heq).1
      have wz : Disjoint D12 (D3 ∪ D4) := by
        rw [𝒠]; intro p hp12 hp34
        have po : p.1 ≠ xv /\ p.2 ≠ xv := by
          rcases 𝒻.1 hp12 with hp1 | hp2
          · rcases 𝒡.1 hp1 with ⟨x, hx2, rfl⟩
            exact ⟨(𝒜.1 (𝒝.1 hx2).1).1, (𝒝.1 hx2).2⟩
          · rcases 𝒡.1 hp2 with ⟨x, hx2, rfl⟩
            exact ⟨(𝒝.1 hx2).2, (𝒜.1 (𝒝.1 hx2).1).1⟩
        rcases 𝒻.1 hp34 with hp3 | hp4
        · rcases 𝒡.1 hp3 with ⟨w, _, rfl⟩; exact po.1 rfl
        · rcases 𝒡.1 hp4 with ⟨w, _, rfl⟩; exact po.2 rfl
      have hDead14 : 14 ≤ #li := by
        have hle := 𝒱 (𝒽 hD12sub aav)
        rw [𝒰 wz, 𝒰 hdj34, 𝒩 _ (fun _ _ h => (Prod.mk.inj h).2), 𝒩 _ (fun _ _ h => (Prod.mk.inj h).1)] at hle
        change 2 * #W2 - 2 ≤ #D12 at hD12c
        omega
      exact da ae hv hn (by change 43 ≤ 4 * #gj + #li; omega)
  ·
    push Not at hv_im
    have hW0s : ∀ x ∈ W0, s x ∈ W0 := fun x hx =>
      𝒜.2 ⟨hv_im x hx, hsA x hx⟩
    obtain ⟨hD12c, hD12sub⟩ := gz W0 (𝓓 W0)
      (fun x hx => ⟨hW0s x hx, hW0s (s x) (hW0s x hx)⟩)
    have hDead12 : 12 ≤ #li := le_trans (by omega) (𝒱 hD12sub)
    exact da ae hv hn (by change 43 ≤ 4 * #gj + #li; change 8 ≤ #gj at hU8; omega)
lemma qk {N : ℕ} (ae : N % 2 = 1) {A W' : Fs (Zm N)}
    (hv : IsValidMod A) (hn : #A = 8) (hW'A : W' ⊆ A) (hW'4 : 4 ≤ #W')
    {p q : Zm N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (jw : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v)
    (hW'L : ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hW'pq : ∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) /\
                       (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) : False := by
  classical
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    cc ae hv hW'A (by omega) hpA hqA hpq hpW hqW jw hW'L hW'pq
  have hp'A : p' ∈ A := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq'A : q' ∈ A := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hp'q' : p' ≠ q' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hpq; exact hpq.symm
  have hp'W : p' ∉ W' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq'W : q' ∉ W' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  let S := (insert q' W').image fun x => 2 * ε * x + C
  let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p'
  have hdj := bq (C := C) ae hv (𝓌 hq'A hW'A) hW'A hp'A
    (fun h => by rcases 𝒦.1 h with rfl | h; exact hp'q' rfl; exact hp'W h) hε
  have hSA : S ⊆ A := fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
  have hTA : T ⊆ A := fun g hg => by rcases 𝒡.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
  have hSc : #S = #W' + 1 := by
    rw [𝒩 _ (fun a b h => ad ae hε (by linear_combination h)), 𝒳 hq'W]
  have hTc : #T = #W' := 𝒩 _ (fun a b h =>
    ak ae (ad ae hε (by linear_combination h)))
  have hle : #S + #T ≤ #A := by
    rw [← 𝒰 hdj]
    exact 𝒱 (𝒽 hSA hTA)
  omega
lemma qj {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) {u v p1 q1 p2 q2 : Zm N}
    (hu : u ∈ A) (hvA : v ∈ A) (hp1 : p1 ∈ A) (hq1 : q1 ∈ A) (hp2 : p2 ∈ A) (hq2 : q2 ∈ A)
    (huv : u ≠ v) (jq : u ≠ p1) (et : u ≠ q1) (kf : u ≠ p2) (dr : u ≠ q2)
    (hvp1 : v ≠ p1) (gp : v ≠ q1) (hvp2 : v ≠ p2) (jj : v ≠ q2)
    (hp1q1 : p1 ≠ q1) (hp1p2 : p1 ≠ p2) (hp1q2 : p1 ≠ q2) (hq1p2 : q1 ≠ p2) (hq1q2 : q1 ≠ q2) (hp2q2 : p2 ≠ q2)
    (hU1 : ¬ ∃ a ∈ A, ∃ b ∈ A, 2 * (p1 - q1) = a - b)
    (hU2 : ¬ ∃ a ∈ A, ∃ b ∈ A, 2 * (p2 - q2) = a - b)
    (hL_other : ∀ x ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)),
      ∀ y ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)), x ≠ y ->
      ¬ ((x = p1 /\ y = q1) \/ (x = q1 /\ y = p1) \/ (x = p2 /\ y = q2) \/ (x = q2 /\ y = p2)) ->
      ∃ a ∈ A, ∃ b ∈ A, 2 * (x - y) = a - b) : False := by
  classical
  let W1 : Fs (Zm N) := {u, v, p2}
  have xq : W1 ⊆ A := by
    intro x hx; simp only [W1, 𝒦, 𝒥] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hW1c : #W1 = 3 := by
    simp [W1, 𝒳, huv, kf, hvp2]
  have hp1W1 : p1 ∉ W1 := by simp [W1, jq.symm, hvp1.symm, hp1p2]
  have hq1W1 : q1 ∉ W1 := by simp [W1, et.symm, gp.symm, hq1p2]
  have hS6 : ∀ z, z ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) ↔
      z = u \/ z = v \/ z = p1 \/ z = q1 \/ z = p2 \/ z = q2 := by
    intro z; simp only [𝒦, 𝒥]
  have hW1L : ∀ x ∈ W1, ∀ y ∈ W1, x ≠ y -> ∃ a ∈ A, ∃ b ∈ A, 2 * (x - y) = a - b := by
    intro x hx y hy hxy
    simp only [W1, 𝒦, 𝒥] at hx hy
    have hx6 : x ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 x).2 (by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hy6 : y ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 y).2 (by
      rcases hy with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    apply hL_other x hx6 y hy6 hxy
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact jq h1 | exact et h1 | exact kf h1 | exact dr h1
      | exact hvp1 h1 | exact gp h1 | exact hvp2 h1 | exact jj h1
      | exact hp1p2.symm h1 | exact hq1p2.symm h1 | exact hp2q2 h1
      | exact jq h2 | exact et h2 | exact kf h2 | exact dr h2
      | exact hvp1 h2 | exact gp h2 | exact hvp2 h2 | exact jj h2
      | exact hp1p2.symm h2 | exact hq1p2.symm h2 | exact hp2q2 h2
  have hW1pq : ∀ x ∈ W1, (∃ a ∈ A, ∃ b ∈ A, 2 * (x - p1) = a - b) /\
      (∃ a ∈ A, ∃ b ∈ A, 2 * (x - q1) = a - b) := by
    intro x hx
    simp only [W1, 𝒦, 𝒥] at hx
    have hx6 : x ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 x).2 (by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have add : p1 ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 p1).2 (Or.inr (Or.inr (Or.inl rfl)))
    have ada : q1 ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 q1).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    constructor
    · apply hL_other x hx6 p1 add
        (by rcases hx with rfl | rfl | rfl <;> [exact jq; exact hvp1; exact hp1p2.symm])
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      rcases hx with rfl | rfl | rfl
      all_goals first
        | exact jq h1 | exact et h1 | exact kf h1 | exact dr h1
        | exact hvp1 h1 | exact gp h1 | exact hvp2 h1 | exact jj h1
        | exact hp1p2.symm h1 | exact hq1p2.symm h1 | exact hp2q2 h1
        | exact hp1q1 h2 | exact hp1p2 h2 | exact hp1q2 h2
    · apply hL_other x hx6 q1 ada
        (by rcases hx with rfl | rfl | rfl <;> [exact et; exact gp; exact hq1p2.symm])
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      rcases hx with rfl | rfl | rfl
      all_goals first
        | exact jq h1 | exact et h1 | exact kf h1 | exact dr h1
        | exact hvp1 h1 | exact gp h1 | exact hvp2 h1 | exact jj h1
        | exact hp1p2.symm h1 | exact hq1p2.symm h1 | exact hp2q2 h1
        | exact hp1q1.symm h2 | exact hq1p2 h2 | exact hq1q2 h2
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    cc ae hv xq (by omega) hp1 hq1 hp1q1 hp1W1 hq1W1 hU1 hW1L hW1pq
  have hq'A : q' ∈ A := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have huq' : u ≠ q' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hvq' : v ≠ q' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq'q2 : q' ≠ q2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hp'q2 : p' ≠ q2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  let W2 : Fs (Zm N) := {u, v, q'}
  have hW2A : W2 ⊆ A := by
    intro x hx; simp only [W2, 𝒦, 𝒥] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hW2c : #W2 = 3 := by simp [W2, 𝒳, huv, huq', hvq']
  have hq2W2 : q2 ∉ W2 := by simp [W2, dr.symm, jj.symm, hq'q2.symm]
  have hW2V : ∀ x ∈ W2, 2 * ε * x + C ∈ A := by
    intro x hx; simp only [W2, 𝒦, 𝒥] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact hV u (𝒬 (by simp [W1]))
    · rw [hx]; exact hV v (𝒬 (by simp [W1]))
    · rw [hx]; exact hV q' (𝓻 q' W1)
  have acz : ∀ x ∈ W2, ∃ a ∈ A, ∃ b ∈ A, 2 * (q2 - x) = a - b := by
    have zi : q2 ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 q2).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have hu6 : u ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 u).2 (Or.inl rfl)
    have hv6 : v ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 v).2 (Or.inr (Or.inl rfl))
    have add : p1 ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 p1).2 (Or.inr (Or.inr (Or.inl rfl)))
    have ada : q1 ∈ ({u, v, p1, q1, p2, q2} : Fs (Zm N)) := (hS6 q1).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    intro x hx; simp only [W2, 𝒦, 𝒥] at hx
    rcases hx with hx | hx | hx
    · rw [hx]
      apply hL_other q2 zi u hu6 dr.symm
      rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hp1q2.symm h1
      · exact hq1q2.symm h1
      · exact hp2q2.symm h1
      · exact kf h2
    · rw [hx]
      apply hL_other q2 zi v hv6 jj.symm
      rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hp1q2.symm h1
      · exact hq1q2.symm h1
      · exact hp2q2.symm h1
      · exact hvp2 h2
    · rw [hx]
      rcases hsw with ⟨_, hq'⟩ | ⟨_, hq'⟩
      · rw [hq']
        apply hL_other q2 zi q1 ada hq1q2.symm
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hp1q2.symm h1
        · exact hq1q2.symm h1
        · exact hp2q2.symm h1
        · exact hq1p2 h2
      · rw [hq']
        apply hL_other q2 zi p1 add hp1q2.symm
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hp1q2.symm h1
        · exact hq1q2.symm h1
        · exact hp2q2.symm h1
        · exact hp1p2 h2
  rcases bc ae hv hW2A (by omega) hε hW2V hq2 hq2W2 acz with hq2V | hq2T
  · have hp2V : 2 * ε * p2 + C ∈ A := hV p2 (𝒬 (by simp [W1]))
    rcases hε with rfl | rfl
    · exact hU2 ⟨2 * 1 * p2 + C, hp2V, 2 * 1 * q2 + C, hq2V, by ring⟩
    · exact hU2 ⟨2 * (-1) * q2 + C, hq2V, 2 * (-1) * p2 + C, hp2V, by ring⟩
  · have htu1 : 4 * ε * u + C - 2 * ε * p' ∈ A := hT u (by simp [W1])
    have htv1 : 4 * ε * v + C - 2 * ε * p' ∈ A := hT v (by simp [W1])
    have htu2 : 4 * ε * u + C - 2 * ε * q2 ∈ A := hq2T u (by simp [W2])
    have htv2 : 4 * ε * v + C - 2 * ε * q2 ∈ A := hq2T v (by simp [W2])
    have cf : (4 * ε * u + C - 2 * ε * p') - (4 * ε * u + C - 2 * ε * q2) =
        (4 * ε * v + C - 2 * ε * p') - (4 * ε * v + C - 2 * ε * q2) := by ring
    have hne : 4 * ε * u + C - 2 * ε * p' ≠ 4 * ε * u + C - 2 * ε * q2 := fun h =>
      hp'q2 (ad ae hε (by linear_combination -h))
    have hdi := ah ae hv htu1 htu2 htv1 htv2 hne cf
    exact huv (ak ae (ad ae hε (by linear_combination hdi.1)))
lemma lt {α : Type} [DecidableEq α] (A : Fs α)
    (isL : α -> α -> Prop) [DecidableRel isL]
    (hL_symm : ∀ x y, isL x y -> isL y x)
    (hn : #A = 8)
    (gy : #(A.offDiag.filter fun p => ¬ isL p.1 p.2) = 8 \/
             #(A.offDiag.filter fun p => ¬ isL p.1 p.2) = 10) :
    (∃ v ∈ A, ∀ x ∈ A.erase v, ∀ y ∈ A.erase v, x ≠ y -> isL x y) \/
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q /\ ¬ isL p q /\
      ∃ W' : Fs α, W' ⊆ A /\ p ∉ W' /\ q ∉ W' /\ 4 ≤ #W' /\
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y) /\
        (∀ x ∈ W', isL x p /\ isL x q)) \/
    (∃ u ∈ A, ∃ v ∈ A, ∃ p1 ∈ A, ∃ q1 ∈ A, ∃ p2 ∈ A, ∃ q2 ∈ A,
      u ≠ v /\ u ≠ p1 /\ u ≠ q1 /\ u ≠ p2 /\ u ≠ q2 /\
      v ≠ p1 /\ v ≠ q1 /\ v ≠ p2 /\ v ≠ q2 /\
      p1 ≠ q1 /\ p1 ≠ p2 /\ p1 ≠ q2 /\ q1 ≠ p2 /\ q1 ≠ q2 /\ p2 ≠ q2 /\
      ¬ isL p1 q1 /\ ¬ isL p2 q2 /\
      ∀ x ∈ ({u, v, p1, q1, p2, q2} : Fs α),
        ∀ y ∈ ({u, v, p1, q1, p2, q2} : Fs α), x ≠ y ->
        ¬ ((x = p1 /\ y = q1) \/ (x = q1 /\ y = p1) \/ (x = p2 /\ y = q2) \/ (x = q2 /\ y = p2)) ->
        isL x y) := by
  let isU : α -> α -> Prop := fun x y => ¬ isL x y
  have al : ∀ x y, isU x y -> isU y x := fun x y h h' => h (hL_symm y x h')
  let am (S : Fs α) := S.offDiag.filter fun p => isU p.1 p.2
  let N_U (S : Fs α) (x : α) := S.filter fun y => y ≠ x /\ isU x y
  change #(am A) = 8 \/ #(am A) = 10 at gy
  have ar : ∀ (S : Fs α) (z : α), z ∈ S ->
      #(am (S.erase z)) + 2 * #(N_U S z) = #(am S) := by
    intro S z hzS
    let E1 := (N_U S z).image fun y => (z, y)
    let E2 := (N_U S z).image fun y => (y, z)
    have fs : am S = am (S.erase z) ∪ (E1 ∪ E2) := by
      ext ⟨a, b⟩
      simp only [am, N_U, E1, E2, 𝒝, 𝒨, 𝒻, 𝒡, 𝒜, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨haS, hbS, hab⟩, hUab⟩
        by_cases haz : a = z
        · subst a; right; left; exact ⟨b, ⟨hbS, hab.symm, hUab⟩, rfl, rfl⟩
        · by_cases hbz : b = z
          · subst b; right; right; exact ⟨a, ⟨haS, hab, al a z hUab⟩, rfl, rfl⟩
          · left; exact ⟨⟨⟨haz, haS⟩, ⟨hbz, hbS⟩, hab⟩, hUab⟩
      · rintro (⟨⟨⟨_, haS⟩, ⟨_, hbS⟩, hab⟩, hUab⟩ | ⟨y, ⟨hyS, hyz, hUzy⟩, rfl, rfl⟩ |
          ⟨y, ⟨hyS, hyz, hUzy⟩, rfl, rfl⟩)
        · exact ⟨⟨haS, hbS, hab⟩, hUab⟩
        · exact ⟨⟨hzS, hyS, hyz.symm⟩, hUzy⟩
        · exact ⟨⟨hyS, hzS, hyz⟩, al z y hUzy⟩
    have hdj12 : Disjoint E1 E2 := by
      rw [𝒠]; intro p hp1 hp2
      rcases 𝒡.1 hp1 with ⟨y1, _, rfl⟩
      rcases 𝒡.1 hp2 with ⟨y2, hy2, heq⟩
      exact (𝒝.1 hy2).2.1 (Prod.mk.inj heq).1
    have aef : Disjoint (am (S.erase z)) (E1 ∪ E2) := by
      rw [𝒠]; intro p hp1 hp2
      rcases 𝒨.1 (𝒝.1 hp1).1 with ⟨h1, h2, _⟩
      rcases 𝒻.1 hp2 with h | h
      · rcases 𝒡.1 h with ⟨_, _, rfl⟩; exact (𝒜.1 h1).1 rfl
      · rcases 𝒡.1 h with ⟨_, _, rfl⟩; exact (𝒜.1 h2).1 rfl
    rw [fs, 𝒰 aef, 𝒰 hdj12, 𝒩 _ (fun _ _ h => (Prod.mk.inj h).2), 𝒩 _ (fun _ _ h => (Prod.mk.inj h).1)]
    omega
  have bn : ∀ (S : Fs α), #(am S) = 0 ->
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y -> isL x y := by
    intro S h0 x hx y hy hxy
    by_contra hU
    have : 0 < #(am S) := 𝒧.2 ⟨(x, y),
      𝒝.2 ⟨𝒨.2 ⟨hx, hy, hxy⟩, hU⟩⟩
    omega
  have gi : ∀ (S : Fs α), #(am S) ≤ 2 ->
      ∃ W' : Fs α, W' ⊆ S /\ #S - 1 ≤ #W' /\ ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y := by
    intro S h2
    by_cases h0 : #(am S) = 0
    · exact ⟨S, 𝓓 S, by omega, bn S h0⟩
    · obtain ⟨⟨x, y⟩, hxy⟩ := 𝒧.1 (by omega : 0 < #(am S))
      rcases 𝒝.1 hxy with ⟨ok, hUxy⟩
      rcases 𝒨.1 ok with ⟨hxS, hyS, hxyne⟩
      have sk : 1 ≤ #(N_U S x) := 𝒧.2 ⟨y, 𝒝.2 ⟨hyS, hxyne.symm, hUxy⟩⟩
      have her := ar S x hxS
      refine ⟨S.erase x, 𝒯 x S, by rw [𝒣 hxS],
        bn (S.erase x) (by omega)⟩
  have cq : ∀ (S : Fs α), #(am S) ≤ 4 ->
      (∃ z ∈ S, 2 ≤ #(N_U S z)) ->
      ∃ W' : Fs α, W' ⊆ S /\ #S - 1 ≤ #W' /\ ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y := by
    intro S h4 ⟨z, hzS, hdz⟩
    have her := ar S z hzS
    refine ⟨S.erase z, 𝒯 z S, by rw [𝒣 hzS],
      bn (S.erase z) (by omega)⟩
  let rx : Prop :=
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q /\ ¬ isL p q /\
      ∃ W' : Fs α, W' ⊆ A /\ p ∉ W' /\ q ∉ W' /\ 4 ≤ #W' /\
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y) /\ (∀ x ∈ W', isL x p /\ isL x q)
  have nm : ∀ (p q : α), p ∈ A -> q ∈ A -> p ≠ q -> isU p q ->
      ∀ W' : Fs α, W' ⊆ A -> p ∉ W' -> q ∉ W' -> 4 ≤ #W' ->
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y) -> (∀ x ∈ W', isL x p /\ isL x q) -> rx :=
    fun p q hp hq hpq hUpq W' hW'A hpW hqW h4 hL hLpq => ⟨p, hp, q, hq, hpq, hUpq, W', hW'A, hpW, hqW, h4, hL, hLpq⟩
  have ej : ∀ (S : Fs α), Even #(am S) := fun S => by
    induction S using 𝕿 with
    | empty => simp [am]
    | @insert z T hzT ih =>
      have her := ar (insert z T) z (𝓻 z T)
      rw [𝖅 hzT] at her
      rcases ih with ⟨k, hk⟩
      exact ⟨k + #(N_U (insert z T) z), by omega⟩
  have jn : ∀ (S : Fs α), ∑ x ∈ S, #(N_U S x) = #(am S) := fun S => by
    have h1 : am S = S.biUnion (fun x => (N_U S x).image fun y => (x, y)) := by
      ext ⟨a, b⟩
      simp only [am, N_U, 𝒝, 𝒨, 𝓄, 𝒡, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨haS, hbS, hab⟩, hUab⟩; exact ⟨a, haS, b, ⟨hbS, hab.symm, hUab⟩, rfl, rfl⟩
      · rintro ⟨x, hxS, y, ⟨hyS, hyx, hUxy⟩, rfl, rfl⟩; exact ⟨⟨hxS, hyS, hyx.symm⟩, hUxy⟩
    rw [h1, 𝔂]
    · refine 𝒸 rfl fun x _ => (𝒩 _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [𝒠]; intro p hp1 hp2
      rcases 𝒡.1 hp1 with ⟨_, _, rfl⟩
      rcases 𝒡.1 hp2 with ⟨_, _, heq⟩
      exact hxy (Prod.mk.inj heq).1.symm
  obtain ⟨v, hvA, hvmax⟩ := 𝖄 A (fun x => #(N_U A x)) (𝒧.1 (by omega))
  have her_v := ar A v hvA
  by_cases hstar : #(am (A.erase v)) = 0
  · exact Or.inl ⟨v, hvA, bn (A.erase v) hstar⟩
  by_cases hrem4 : #(am (A.erase v)) ≤ 4
  · right; left
    let R := A.erase v
    change #(am R) ≠ 0 at hstar
    change #(am R) ≤ 4 at hrem4
    have hRc : #R = 7 := by rw [𝒣 hvA, hn]
    obtain ⟨⟨p, q⟩, hpq_mem⟩ := 𝒧.1 (by omega : 0 < #(am R))
    rcases 𝒝.1 hpq_mem with ⟨wd, hUpq⟩
    rcases 𝒨.1 wd with ⟨hpR, hqR, hpq⟩
    have hpA : p ∈ A := 𝒭 hpR
    have hqA : q ∈ A := 𝒭 hqR
    let R' := (R.erase p).erase q
    have hR'c : #R' = 5 := by
      rw [𝒣 (𝒜.2 ⟨hpq.symm, hqR⟩), 𝒣 hpR, hRc]
    let nh := ((am R).erase (p, q)).erase (q, p)
    have zg : (q, p) ∈ am R :=
      𝒝.2 ⟨𝒨.2 ⟨hqR, hpR, hpq.symm⟩, al p q hUpq⟩
    have ug : #nh ≤ 2 := by
      have hne : (q, p) ≠ (p, q) := fun h => hpq (Prod.mk.inj h).1.symm
      rw [𝒣 (𝒜.2 ⟨hne, zg⟩), 𝒣 hpq_mem]
      omega
    have kx' : ∀ W' : Fs α, W' ⊆ R' -> 4 ≤ #W' ->
        (∀ e ∈ nh, e.1 ∉ W' \/ e.2 ∉ W') ->
        (∀ e ∈ nh, (e.1 = p \/ e.1 = q) -> e.2 ∉ W') ->
        (∀ e ∈ nh, (e.2 = p \/ e.2 = q) -> e.1 ∉ W') -> rx := by
      intro W' hW'R' hW'4 hno_in hno_pq1 hno_pq2
      have hW'subR : W' ⊆ R := hW'R'.trans ((𝒯 _ _).trans (𝒯 _ _))
      have hpW' : p ∉ W' := fun h => (𝒜.1 (𝒜.1 (hW'R' h)).2).1 rfl
      have hqW' : q ∉ W' := fun h => (𝒜.1 (hW'R' h)).1 rfl
      refine nm p q hpA hqA hpq hUpq W' (hW'subR.trans (𝒯 _ _)) hpW' hqW' hW'4 ?_ ?_
      · intro x hx y hy hxy
        by_contra hUxy
        have ig : (x, y) ∈ nh := 𝒜.2 ⟨fun h => hqW' ((Prod.mk.inj h).1 ▸ hx),
          𝒜.2 ⟨fun h => hpW' ((Prod.mk.inj h).1 ▸ hx),
            𝒝.2 ⟨𝒨.2 ⟨hW'subR hx, hW'subR hy, hxy⟩, hUxy⟩⟩⟩
        rcases hno_in (x, y) ig with h1 | h2
        · exact h1 hx
        · exact h2 hy
      · intro x hx
        constructor
        · by_contra hUxp
          have ig : (x, p) ∈ nh := 𝒜.2 ⟨fun h => hqW' ((Prod.mk.inj h).1 ▸ hx),
            𝒜.2 ⟨fun h => hpW' ((Prod.mk.inj h).1 ▸ hx),
              𝒝.2 ⟨𝒨.2 ⟨hW'subR hx, hpR, fun h => hpW' (by dsimp at h; exact h ▸ hx)⟩, hUxp⟩⟩⟩
          exact hno_pq2 (x, p) ig (Or.inl rfl) hx
        · by_contra hUxq
          have ig : (x, q) ∈ nh := 𝒜.2 ⟨fun h => hqW' ((Prod.mk.inj h).1 ▸ hx),
            𝒜.2 ⟨fun h => hpW' ((Prod.mk.inj h).1 ▸ hx),
              𝒝.2 ⟨𝒨.2 ⟨hW'subR hx, hqR, fun h => hqW' (by dsimp at h; exact h ▸ hx)⟩, hUxq⟩⟩⟩
          exact hno_pq2 (x, q) ig (Or.inr rfl) hx
    by_cases hRest0 : #nh = 0
    · exact kx' R' (𝓓 R') (by omega)
        (fun e he => by have := 𝒧.2 ⟨e, he⟩; omega)
        (fun e he => by have := 𝒧.2 ⟨e, he⟩; omega)
        (fun e he => by have := 𝒧.2 ⟨e, he⟩; omega)
    · obtain ⟨⟨r, s⟩, hrs_mem⟩ := 𝒧.1 (by omega : 0 < #nh)
      have vz : (r, s) ∈ am R := 𝒭 (𝒭 hrs_mem)
      rcases 𝒝.1 vz with ⟨hrsO, hUrs⟩
      rcases 𝒨.1 hrsO with ⟨hrR, hsR, hrs⟩
      have hsr_mem : (s, r) ∈ nh := by
        have h1 : (r, s) ≠ (q, p) := (𝒜.1 hrs_mem).1
        have h2 : (r, s) ≠ (p, q) := (𝒜.1 (𝒜.1 hrs_mem).2).1
        refine 𝒜.2 ⟨fun h => h2 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
          𝒜.2 ⟨fun h => h1 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
            𝒝.2 ⟨𝒨.2 ⟨hsR, hrR, hrs.symm⟩, al r s hUrs⟩⟩⟩
      have gg : nh = {(r, s), (s, r)} := by
        symm; apply 𝒤
        · intro e he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl <;> assumption
        · rw [𝒲 (fun h => hrs (Prod.mk.inj h).1)]; exact ug
      have hex_z : ∃ z ∈ R', z = r \/ z = s := by
        by_cases hr' : r ∈ R'
        · exact ⟨r, hr', Or.inl rfl⟩
        · by_cases hs' : s ∈ R'
          · exact ⟨s, hs', Or.inr rfl⟩
          · exfalso
            have hrpq : r = p \/ r = q := by
              by_contra h; push Not at h
              exact hr' (𝒜.2 ⟨h.2, 𝒜.2 ⟨h.1, hrR⟩⟩)
            have hspq : s = p \/ s = q := by
              by_contra h; push Not at h
              exact hs' (𝒜.2 ⟨h.2, 𝒜.2 ⟨h.1, hsR⟩⟩)
            have h1 : (r, s) ≠ (q, p) := (𝒜.1 hrs_mem).1
            have h2 : (r, s) ≠ (p, q) := (𝒜.1 (𝒜.1 hrs_mem).2).1
            rcases hrpq with rfl | rfl <;> rcases hspq with rfl | rfl
            · exact hrs rfl
            · exact h2 rfl
            · exact h1 rfl
            · exact hrs rfl
      rcases hex_z with ⟨z, hzR', hzr | hzs⟩
      · refine kx' (R'.erase z) (𝒯 z R') (by rw [𝒣 hzR', hR'c]) ?_ ?_ ?_
        · intro e he; rw [gg] at he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl
          · left; exact hzr ▸ 𝓈 z R'
          · right; exact hzr ▸ 𝓈 z R'
        · intro e he hpq1; rw [gg] at he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl
          · exfalso; rcases hpq1 with rfl | rfl
            · exact (𝒜.1 (𝒜.1 (hzr ▸ hzR')).2).1 rfl
            · exact (𝒜.1 (hzr ▸ hzR')).1 rfl
          · exact hzr ▸ 𝓈 z R'
        · intro e he hpq2; rw [gg] at he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl
          · exact hzr ▸ 𝓈 z R'
          · exfalso; rcases hpq2 with rfl | rfl
            · exact (𝒜.1 (𝒜.1 (hzr ▸ hzR')).2).1 rfl
            · exact (𝒜.1 (hzr ▸ hzR')).1 rfl
      · refine kx' (R'.erase z) (𝒯 z R') (by rw [𝒣 hzR', hR'c]) ?_ ?_ ?_
        · intro e he; rw [gg] at he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl
          · right; exact hzs ▸ 𝓈 z R'
          · left; exact hzs ▸ 𝓈 z R'
        · intro e he hpq1; rw [gg] at he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl
          · exact hzs ▸ 𝓈 z R'
          · exfalso; rcases hpq1 with rfl | rfl
            · exact (𝒜.1 (𝒜.1 (hzs ▸ hzR')).2).1 rfl
            · exact (𝒜.1 (hzs ▸ hzR')).1 rfl
        · intro e he hpq2; rw [gg] at he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl
          · exfalso; rcases hpq2 with rfl | rfl
            · exact (𝒜.1 (𝒜.1 (hzs ▸ hzR')).2).1 rfl
            · exact (𝒜.1 (hzs ▸ hzR')).1 rfl
          · exact hzs ▸ 𝓈 z R'
  have ll : ∀ x ∈ A, #(N_U A x) ≤ 2 := by
    intro x hx
    have hle := hvmax x hx
    rcases ej (A.erase v) with ⟨k, hk⟩
    rcases gy with h8 | h10 <;> omega
  let gn : α -> α -> Prop := fun p q =>
    p ∈ A /\ q ∈ A /\ p ≠ q /\ isU p q /\ #(N_U A p) = 1 /\ #(N_U A q) = 1
  have an : ∀ {p q y : α}, gn p q -> y ∈ A -> y ≠ p -> y ≠ q -> isL p y /\ isL q y := by
    rintro p q y ⟨hpA, hqA, hpq, hUpq, hdp, hdq⟩ hyA hyp hyq
    constructor
    · by_contra hUpy
      have be : ({q, y} : Fs α) ⊆ N_U A p := by
        intro z hz; simp only [𝒦, 𝒥] at hz
        rcases hz with rfl | rfl
        · exact 𝒝.2 ⟨hqA, hpq.symm, hUpq⟩
        · exact 𝒝.2 ⟨hyA, hyp, hUpy⟩
      have := 𝒱 be; rw [𝒲 hyq.symm] at this; omega
    · by_contra hUqy
      have be : ({p, y} : Fs α) ⊆ N_U A q := by
        intro z hz; simp only [𝒦, 𝒥] at hz
        rcases hz with hz | hz
        · rw [hz]; exact 𝒝.2 ⟨hpA, hpq, al p q hUpq⟩
        · rw [hz]; exact 𝒝.2 ⟨hyA, hyq, hUqy⟩
      have := 𝒱 be; rw [𝒲 hyp.symm] at this; omega
  by_cases h2iso : ∃ p1 q1 p2 q2, gn p1 q1 /\ gn p2 q2 /\
      p1 ≠ p2 /\ p1 ≠ q2 /\ q1 ≠ p2 /\ q1 ≠ q2
  · right; right
    rcases h2iso with ⟨p1, q1, p2, q2, hi1, hi2, hp1p2, hp1q2, hq1p2, hq1q2⟩
    rcases hi1 with ⟨wg, hq1A, hp1q1, hU1, hdp1, hdq1⟩
    rcases hi2 with ⟨hp2A, hq2A, hp2q2, hU2, zu, zt⟩
    let R4 := (((A.erase p1).erase q1).erase p2).erase q2
    have hR4c : #R4 = 4 := by
      rw [𝒣 (𝒜.2 ⟨hp2q2.symm, 𝒜.2 ⟨hq1q2.symm,
            𝒜.2 ⟨hp1q2.symm, hq2A⟩⟩⟩), 𝒣 (𝒜.2 ⟨hq1p2.symm, 𝒜.2 ⟨hp1p2.symm, hp2A⟩⟩), 𝒣 (𝒜.2 ⟨hp1q1.symm, hq1A⟩), 𝒣 wg, hn]
    have lx : R4 ⊆ A := (𝒯 _ _).trans ((𝒯 _ _).trans
      ((𝒯 _ _).trans (𝒯 _ _)))
    have aam : #(am R4) ≤ 10 := by
      have be : am R4 ⊆ am A := fun e he => by
        rcases 𝒝.1 he with ⟨hO, hU⟩
        rcases 𝒨.1 hO with ⟨h1, h2, hne⟩
        exact 𝒝.2 ⟨𝒨.2 ⟨lx h1, lx h2, hne⟩, hU⟩
      have := 𝒱 be; rcases gy with h | h <;> omega
    have hL_ex : ∃ u ∈ R4, ∃ v ∈ R4, u ≠ v /\ isL u v := by
      by_contra hno
      push Not at hno
      have heq : am R4 = R4.offDiag := by
        ext ⟨a, b⟩; simp only [am, 𝒝, 𝒨]
        exact ⟨fun h => h.1, fun h => ⟨h, hno a h.1 b h.2.1 h.2.2⟩⟩
      have h12 : #R4.offDiag = 12 := by rw [𝓏, hR4c]
      rw [heq, h12] at aam; omega
    rcases hL_ex with ⟨u, huR4, w, hwR4, huw, hLuw⟩
    have huA : u ∈ A := lx huR4
    have hwA : w ∈ A := lx hwR4
    have dr : u ≠ q2 := (𝒜.1 huR4).1
    have kf : u ≠ p2 := (𝒜.1 (𝒜.1 huR4).2).1
    have et : u ≠ q1 := (𝒜.1 (𝒜.1 (𝒜.1 huR4).2).2).1
    have jq : u ≠ p1 := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 huR4).2).2).2).1
    have vi : w ≠ q2 := (𝒜.1 hwR4).1
    have vk : w ≠ p2 := (𝒜.1 (𝒜.1 hwR4).2).1
    have vj : w ≠ q1 := (𝒜.1 (𝒜.1 (𝒜.1 hwR4).2).2).1
    have vl : w ≠ p1 := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hwR4).2).2).2).1
    refine ⟨u, huA, w, hwA, p1, wg, q1, hq1A, p2, hp2A, q2, hq2A,
      huw, jq, et, kf, dr, vl, vj, vk, vi,
      hp1q1, hp1p2, hp1q2, hq1p2, hq1q2, hp2q2, hU1, hU2, ?_⟩
    have hi1' : gn p1 q1 := ⟨wg, hq1A, hp1q1, hU1, hdp1, hdq1⟩
    have hi2' : gn p2 q2 := ⟨hp2A, hq2A, hp2q2, hU2, zu, zt⟩
    intro x hx y hy hxy ld
    simp only [𝒦, 𝒥] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hLuw
      | exact hL_symm _ _ hLuw
      | exact absurd (Or.inl ⟨rfl, rfl⟩) ld
      | exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) ld
      | exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ld
      | exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ld
      | exact (an hi1' huA jq et).1
      | exact (an hi1' huA jq et).2
      | exact hL_symm _ _ (an hi1' huA jq et).1
      | exact hL_symm _ _ (an hi1' huA jq et).2
      | exact (an hi1' hwA vl vj).1
      | exact (an hi1' hwA vl vj).2
      | exact hL_symm _ _ (an hi1' hwA vl vj).1
      | exact hL_symm _ _ (an hi1' hwA vl vj).2
      | exact (an hi2' huA kf dr).1
      | exact (an hi2' huA kf dr).2
      | exact hL_symm _ _ (an hi2' huA kf dr).1
      | exact hL_symm _ _ (an hi2' huA kf dr).2
      | exact (an hi2' hwA vk vi).1
      | exact (an hi2' hwA vk vi).2
      | exact hL_symm _ _ (an hi2' hwA vk vi).1
      | exact hL_symm _ _ (an hi2' hwA vk vi).2
      | exact (an hi1' hp2A hp1p2.symm hq1p2.symm).1
      | exact (an hi1' hp2A hp1p2.symm hq1p2.symm).2
      | exact hL_symm _ _ (an hi1' hp2A hp1p2.symm hq1p2.symm).1
      | exact hL_symm _ _ (an hi1' hp2A hp1p2.symm hq1p2.symm).2
      | exact (an hi1' hq2A hp1q2.symm hq1q2.symm).1
      | exact (an hi1' hq2A hp1q2.symm hq1q2.symm).2
      | exact hL_symm _ _ (an hi1' hq2A hp1q2.symm hq1q2.symm).1
      | exact hL_symm _ _ (an hi1' hq2A hp1q2.symm hq1q2.symm).2
  right; left
  by_cases h1iso : ∃ p q, gn p q
  · rcases h1iso with ⟨p, q, hpA, hqA, hpq, hUpq, hdp, hdq⟩
    have wp : gn p q := ⟨hpA, hqA, hpq, hUpq, hdp, hdq⟩
    let H := (A.erase p).erase q
    have hHc : #H = 6 := by rw [𝒣 (𝒜.2 ⟨hpq.symm, hqA⟩), 𝒣 hpA, hn]
    have hHA : H ⊆ A := (𝒯 _ _).trans (𝒯 _ _)
    have hH_U : #(am H) ≤ 8 := by
      have h1 := ar A p hpA
      have h2 := ar (A.erase p) q (𝒜.2 ⟨hpq.symm, hqA⟩)
      have hq_in_Ap : #(N_U (A.erase p) q) = 0 := by
        rw [𝓰, 𝓚]
        intro y hy
        rcases 𝒝.1 hy with ⟨hyAp, hyq, hUqy⟩
        rcases 𝒜.1 hyAp with ⟨hyp, hyA⟩
        exact hUqy (an wp hyA hyp hyq).2
      change #(am H) + 2 * #(N_U (A.erase p) q) = #(am (A.erase p)) at h2
      rcases gy with h | h <;> omega
    have jg : ∀ x ∈ H, N_U H x = N_U A x := fun x hx => by
      have hxq : x ≠ q := (𝒜.1 hx).1
      have hxp : x ≠ p := (𝒜.1 (𝒜.1 hx).2).1
      have hxA : x ∈ A := hHA hx
      ext y; simp only [N_U, H, 𝒝, 𝒜]
      constructor
      · rintro ⟨⟨_, _, hyA⟩, hyx, hUxy⟩; exact ⟨hyA, hyx, hUxy⟩
      · rintro ⟨hyA, hyx, hUxy⟩
        have hyp : y ≠ p := fun h => al x p (h ▸ hUxy) (an wp hxA hxp hxq).1
        have hyq : y ≠ q := fun h => al x q (h ▸ hUxy) (an wp hxA hxp hxq).2
        exact ⟨⟨hyq, hyp, hyA⟩, hyx, hUxy⟩
    have lg : ∀ a ∈ H, ∀ b ∈ H, a ≠ b -> isU a b -> #(N_U H a) = 2 \/ #(N_U H b) = 2 := by
      intro a ha b hb hab hUab
      have hda_pos : 1 ≤ #(N_U H a) := 𝒧.2 ⟨b, 𝒝.2 ⟨hb, hab.symm, hUab⟩⟩
      have hdb_pos : 1 ≤ #(N_U H b) := 𝒧.2 ⟨a, 𝒝.2 ⟨ha, hab, al a b hUab⟩⟩
      have ael : #(N_U H a) ≤ 2 := by rw [jg a ha]; exact ll a (hHA ha)
      have hdb2 : #(N_U H b) ≤ 2 := by rw [jg b hb]; exact ll b (hHA hb)
      by_contra ld; push Not at ld
      have hda1 : #(N_U A a) = 1 := by rw [← jg a ha]; omega
      have hdb1 : #(N_U A b) = 1 := by rw [← jg b hb]; omega
      have haq : a ≠ q := (𝒜.1 ha).1
      have hap : a ≠ p := (𝒜.1 (𝒜.1 ha).2).1
      have hbq : b ≠ q := (𝒜.1 hb).1
      have hbp : b ≠ p := (𝒜.1 (𝒜.1 hb).2).1
      exact h2iso ⟨p, q, a, b, wp, ⟨hHA ha, hHA hb, hab, hUab, hda1, hdb1⟩,
        hap.symm, hbp.symm, haq.symm, hbq.symm⟩
    have hW'_ex : ∃ W' : Fs α, W' ⊆ H /\ 4 ≤ #W' /\ ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y := by
      by_cases hH0 : #(am H) = 0
      · exact ⟨H, 𝓓 H, by omega, bn H hH0⟩
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := 𝒧.1 (by omega : 0 < #(am H))
      rcases 𝒝.1 hxy0 with ⟨ok, hUxy⟩
      rcases 𝒨.1 ok with ⟨hx0, hy0, hxyne⟩
      have wu : ∃ z ∈ H, #(N_U H z) = 2 := by
        rcases lg x0 hx0 y0 hy0 hxyne hUxy with h | h
        · exact ⟨x0, hx0, h⟩
        · exact ⟨y0, hy0, h⟩
      rcases wu with ⟨z, hzH, hdz⟩
      let H' := H.erase z
      have hH'c : #H' = 5 := by rw [𝒣 hzH, hHc]
      have hH'U : #(am H') ≤ 4 := by
        have h1 := ar H z hzH
        change #(am H') + 2 * #(N_U H z) = #(am H) at h1
        omega
      by_cases hH'2 : #(am H') ≤ 2
      · obtain ⟨W', hW'H', hW'c, hW'L⟩ := gi H' hH'2
        exact ⟨W', hW'H'.trans (𝒯 z H), by omega, hW'L⟩
      by_cases hH'deg2 : ∃ w ∈ H', 2 ≤ #(N_U H' w)
      · obtain ⟨W', hW'H', hW'c, hW'L⟩ := cq H' hH'U hH'deg2
        exact ⟨W', hW'H'.trans (𝒯 z H), by omega, hW'L⟩
      push Not at hH'deg2
      have hH'U4 : #(am H') = 4 := by
        rcases ej H' with ⟨k, hk⟩; omega
      obtain ⟨⟨a, b⟩, hab_mem⟩ := 𝒧.1 (by omega : 0 < #(am H'))
      rcases 𝒝.1 hab_mem with ⟨habO, hUab⟩
      rcases 𝒨.1 habO with ⟨haH', hbH', hab⟩
      have lw : (b, a) ∈ am H' :=
        𝒝.2 ⟨𝒨.2 ⟨hbH', haH', hab.symm⟩, al a b hUab⟩
      let E' := ((am H').erase (a, b)).erase (b, a)
      have hE'2 : #E' = 2 := by
        rw [𝒣 (𝒜.2 ⟨fun h => hab (Prod.mk.inj h).1.symm, lw⟩), 𝒣 hab_mem, hH'U4]
      obtain ⟨⟨c, d⟩, hcd_mem⟩ := 𝒧.1 (by omega : 0 < #E')
      have sl : (c, d) ∈ am H' := 𝒭 (𝒭 hcd_mem)
      rcases 𝒝.1 sl with ⟨hcdO, hUcd⟩
      rcases 𝒨.1 hcdO with ⟨hcH', hdH', hcd⟩
      have zw : (d, c) ∈ E' := by
        have h1 : (c, d) ≠ (b, a) := (𝒜.1 hcd_mem).1
        have h2 : (c, d) ≠ (a, b) := (𝒜.1 (𝒜.1 hcd_mem).2).1
        refine 𝒜.2 ⟨fun h => h2 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
          𝒜.2 ⟨fun h => h1 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
            𝒝.2 ⟨𝒨.2 ⟨hdH', hcH', hcd.symm⟩, al c d hUcd⟩⟩⟩
      have hU_H'_eq : am H' = {(a, b), (b, a), (c, d), (d, c)} := by
        have hE'eq : E' = {(c, d), (d, c)} := by
          symm; apply 𝒤
          · intro e he; simp only [𝒦, 𝒥] at he
            rcases he with rfl | rfl <;> assumption
          · rw [𝒲 (fun h => hcd (Prod.mk.inj h).1)]; omega
        ext e; constructor
        · intro he
          by_cases h1 : e = (a, b); · simp [h1]
          by_cases h2 : e = (b, a); · simp [h2]
          have : e ∈ E' := 𝒜.2 ⟨h2, 𝒜.2 ⟨h1, he⟩⟩
          rw [hE'eq] at this; simp only [𝒦, 𝒥] at this ⊢
          rcases this with rfl | rfl <;> simp
        · intro he; simp only [𝒦, 𝒥] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact hab_mem
          · exact lw
          · exact sl
          · exact 𝒭 (𝒭 zw)
      have gr : a ≠ c /\ a ≠ d /\ b ≠ c /\ b ≠ d := by
        have fo : ∀ (x y1 y2 : α), x ∈ H' -> y1 ∈ H' -> y2 ∈ H' ->
            y1 ≠ x -> y2 ≠ x -> isU x y1 -> isU x y2 -> y1 = y2 := fun x y1 y2 hx hy1 hy2 h1 h2 hu1 hu2 => by
          by_contra h12
          have be : ({y1, y2} : Fs α) ⊆ N_U H' x := by
            intro w hw; simp only [𝒦, 𝒥] at hw
            rcases hw with hw | hw
            · rw [hw]; exact 𝒝.2 ⟨hy1, h1, hu1⟩
            · rw [hw]; exact 𝒝.2 ⟨hy2, h2, hu2⟩
          have := 𝒱 be; rw [𝒲 h12] at this
          have := hH'deg2 x hx; omega
        have h1 : (c, d) ≠ (b, a) := (𝒜.1 hcd_mem).1
        have h2 : (c, d) ≠ (a, b) := (𝒜.1 (𝒜.1 hcd_mem).2).1
        refine ⟨fun h => h2 (by
            have hdb : d = b := fo c d b hcH' hdH' hbH' hcd.symm (h ▸ hab.symm) hUcd (h ▸ hUab)
            rw [h, hdb]),
          fun h => h1 (by
            have hcb : c = b := fo d c b hdH' hcH' hbH' hcd (h ▸ hab.symm) (al c d hUcd) (h ▸ hUab)
            rw [h, hcb]),
          fun h => h1 (by
            have hda : d = a := fo c d a hcH' hdH' haH' hcd.symm (h ▸ hab) hUcd (h ▸ al a b hUab)
            rw [h, hda]),
          fun h => h2 (by
            have hca : c = a := fo d c a hdH' hcH' haH' hcd (h ▸ hab) (al c d hUcd) (h ▸ al a b hUab)
            rw [h, hca])⟩
      have jd : ∀ x ∈ H', #(N_U H x) = #(N_U H' x) + (if isU x z then 1 else 0) := fun x hx => by
        have hxz : x ≠ z := (𝒜.1 hx).1
        by_cases hUxz : isU x z
        · rw [if_pos hUxz]
          have heq : N_U H x = insert z (N_U H' x) := by
            ext y; simp only [N_U, H', 𝒝, 𝒦, 𝒜]
            constructor
            · rintro ⟨hyH, hyx, hUxy⟩
              by_cases hyz : y = z; exact Or.inl hyz; exact Or.inr ⟨⟨hyz, hyH⟩, hyx, hUxy⟩
            · rintro (rfl | ⟨⟨_, hyH⟩, hyx, hUxy⟩)
              · exact ⟨hzH, hxz.symm, hUxz⟩
              · exact ⟨hyH, hyx, hUxy⟩
          rw [heq, 𝒳 (fun h => (𝒜.1 (𝒝.1 h).1).1 rfl)]
        · rw [if_neg hUxz, add_zero]; congr 1
          ext y; simp only [N_U, H', 𝒝, 𝒜]
          constructor
          · rintro ⟨hyH, hyx, hUxy⟩; exact ⟨⟨fun h => hUxz (h ▸ hUxy), hyH⟩, hyx, hUxy⟩
          · rintro ⟨⟨_, hyH⟩, hyx, hUxy⟩; exact ⟨hyH, hyx, hUxy⟩
      have hz_ab : isU z a \/ isU z b := by
        rcases lg a (𝒭 haH') b (𝒭 hbH') hab hUab with h | h
        · left; have hdl := jd a haH'; have hlt := hH'deg2 a haH'; by_contra hno
          rw [if_neg (fun h' => al a z h' hno)] at hdl; omega
        · right; have hdl := jd b hbH'; have hlt := hH'deg2 b hbH'; by_contra hno
          rw [if_neg (fun h' => al b z h' hno)] at hdl; omega
      have hz_cd : isU z c \/ isU z d := by
        rcases lg c (𝒭 hcH') d (𝒭 hdH') hcd hUcd with h | h
        · left; have hdl := jd c hcH'; have hlt := hH'deg2 c hcH'; by_contra hno
          rw [if_neg (fun h' => al c z h' hno)] at hdl; omega
        · right; have hdl := jd d hdH'; have hlt := hH'deg2 d hdH'; by_contra hno
          rw [if_neg (fun h' => al d z h' hno)] at hdl; omega
      have ja : ∀ a' c', (a' = a \/ a' = b) -> (c' = c \/ c' = d) ->
          isU z a' -> isU z c' ->
          ∃ W' : Fs α, W' ⊆ H /\ 4 ≤ #W' /\ ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y := by
        intro a' c' ha' hc' hza' hzc'
        have ha'H' : a' ∈ H' := by rcases ha' with rfl | rfl <;> assumption
        have hc'H' : c' ∈ H' := by rcases hc' with rfl | rfl <;> assumption
        have ha'c' : a' ≠ c' := by
          rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
          · exact gr.1
          · exact gr.2.1
          · exact gr.2.2.1
          · exact gr.2.2.2
        have ha'z : a' ≠ z := (𝒜.1 ha'H').1
        have hc'z : c' ≠ z := (𝒜.1 hc'H').1
        have yg : N_U H z = {a', c'} := by
          symm; apply 𝒤
          · intro w hw; simp only [𝒦, 𝒥] at hw
            rcases hw with rfl | rfl
            · exact 𝒝.2 ⟨𝒭 ha'H', ha'z, hza'⟩
            · exact 𝒝.2 ⟨𝒭 hc'H', hc'z, hzc'⟩
          · rw [𝒲 ha'c', hdz]
        let W' := (H.erase a').erase c'
        refine ⟨W', (𝒯 _ _).trans (𝒯 _ _), ?_, ?_⟩
        · rw [𝒣 (𝒜.2 ⟨ha'c'.symm, 𝒭 hc'H'⟩), 𝒣 (𝒭 ha'H'), hHc]
        · intro x hx y hy hxy
          by_contra hUxy
          have hxc' : x ≠ c' := (𝒜.1 hx).1
          have hxa' : x ≠ a' := (𝒜.1 (𝒜.1 hx).2).1
          have hxH : x ∈ H := (𝒜.1 (𝒜.1 hx).2).2
          have hyc' : y ≠ c' := (𝒜.1 hy).1
          have hya' : y ≠ a' := (𝒜.1 (𝒜.1 hy).2).1
          have hyH : y ∈ H := (𝒜.1 (𝒜.1 hy).2).2
          by_cases hxz : x = z
          · subst hxz
            have acm : y ∈ N_U H x := 𝒝.2 ⟨hyH, hxy.symm, hUxy⟩
            rw [yg] at acm; simp at acm; rcases acm with rfl | rfl; exact hya' rfl; exact hyc' rfl
          by_cases hyz : y = z
          · subst hyz
            have acp : x ∈ N_U H y := 𝒝.2 ⟨hxH, hxy, al x y hUxy⟩
            rw [yg] at acp; simp at acp; rcases acp with rfl | rfl; exact hxa' rfl; exact hxc' rfl
          have ig : (x, y) ∈ am H' := 𝒝.2
            ⟨𝒨.2 ⟨𝒜.2 ⟨hxz, hxH⟩, 𝒜.2 ⟨hyz, hyH⟩, hxy⟩, hUxy⟩
          rw [hU_H'_eq] at ig; simp only [𝒦, 𝒥, Prod.mk.injEq] at ig
          rcases ig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ha' with rfl | rfl; exact hxa' rfl; exact hya' rfl
          · rcases ha' with rfl | rfl; exact hya' rfl; exact hxa' rfl
          · rcases hc' with rfl | rfl; exact hxc' rfl; exact hyc' rfl
          · rcases hc' with rfl | rfl; exact hyc' rfl; exact hxc' rfl
      rcases hz_ab with h1 | h1 <;> rcases hz_cd with h2 | h2
      · exact ja a c (Or.inl rfl) (Or.inl rfl) h1 h2
      · exact ja a d (Or.inl rfl) (Or.inr rfl) h1 h2
      · exact ja b c (Or.inr rfl) (Or.inl rfl) h1 h2
      · exact ja b d (Or.inr rfl) (Or.inr rfl) h1 h2
    rcases hW'_ex with ⟨W', hW'H, hW'4, hW'L⟩
    refine nm p q hpA hqA hpq hUpq W' (hW'H.trans hHA)
      (fun h => (𝒜.1 (𝒜.1 (hW'H h)).2).1 rfl)
      (fun h => (𝒜.1 (hW'H h)).1 rfl) hW'4 hW'L ?_
    intro x hx
    have hxH := hW'H hx
    have hxq : x ≠ q := (𝒜.1 hxH).1
    have hxp : x ≠ p := (𝒜.1 (𝒜.1 hxH).2).1
    have h := an wp (hHA hxH) hxp hxq
    exact ⟨hL_symm _ _ h.1, hL_symm _ _ h.2⟩
  have jc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b -> isU a b -> #(N_U A a) = 2 \/ #(N_U A b) = 2 := by
    intro a ha b hb hab hUab
    have hda1 : 1 ≤ #(N_U A a) := 𝒧.2 ⟨b, 𝒝.2 ⟨hb, hab.symm, hUab⟩⟩
    have hdb1 : 1 ≤ #(N_U A b) := 𝒧.2 ⟨a, 𝒝.2 ⟨ha, hab, al a b hUab⟩⟩
    have ael := ll a ha; have hdb2 := ll b hb
    by_contra ld; push Not at ld
    exact h1iso ⟨a, b, ha, hb, hab, hUab, by omega, by omega⟩
  have gw : ∀ p q r, p ∈ A -> q ∈ A -> r ∈ A ->
      p ≠ q -> q ≠ r -> p ≠ r -> isU p q -> isU q r ->
      #(N_U A p) = 1 -> #(N_U A q) = 2 -> #(N_U A r) = 2 -> rx := by
    intro p q r hpA hqA hrA hpq hqr hpr hUpq hUqr hdp hdq hdr
    let Npq := ((A.erase p).erase q).erase r
    have bt : Npq ⊆ A := (𝒯 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))
    have abw : #Npq = 5 := by
      rw [𝒣 (𝒜.2 ⟨hqr.symm, 𝒜.2 ⟨hpr.symm, hrA⟩⟩), 𝒣 (𝒜.2 ⟨hpq.symm, hqA⟩), 𝒣 hpA, hn]
    have fu : N_U A p = {q} := by
      symm; apply 𝒤
      · intro y hy; rw [𝒥.1 hy]; exact 𝒝.2 ⟨hqA, hpq.symm, hUpq⟩
      · rw [𝓥, hdp]
    have gs : N_U A q = {p, r} := by
      symm; apply 𝒤
      · intro y hy; simp only [𝒦, 𝒥] at hy
        rcases hy with hy | hy
        · rw [hy]; exact 𝒝.2 ⟨hpA, hpq, al p q hUpq⟩
        · rw [hy]; exact 𝒝.2 ⟨hrA, hqr.symm, hUqr⟩
      · rw [𝒲 hpr, hdq]
    have rs : ∀ x ∈ Npq, isL x p /\ isL x q := fun x hx => by
      have hxr : x ≠ r := (𝒜.1 hx).1
      have hxq : x ≠ q := (𝒜.1 (𝒜.1 hx).2).1
      have hxp : x ≠ p := (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).1
      have hxA : x ∈ A := bt hx
      constructor
      · by_contra hUxp
        have : x ∈ N_U A p := 𝒝.2 ⟨hxA, hxp, al x p hUxp⟩
        rw [fu, 𝒥] at this; exact hxq this
      · by_contra hUxq
        have : x ∈ N_U A q := 𝒝.2 ⟨hxA, hxq, al x q hUxq⟩
        rw [gs] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxr rfl
    have hprL : isL p r := by
      by_contra hUpr
      have : r ∈ N_U A p := 𝒝.2 ⟨hrA, hpr.symm, hUpr⟩
      rw [fu, 𝒥] at this; exact hqr this.symm
    obtain ⟨s, hsNr, hsq⟩ := 𝓉 (by omega : 1 < #(N_U A r)) q
    rcases 𝒝.1 hsNr with ⟨hsA, hsr, hUrs⟩
    have hsp : s ≠ p := fun h => (al r p (h ▸ hUrs)) hprL
    have hsNpq : s ∈ Npq := 𝒜.2 ⟨hsr, 𝒜.2 ⟨hsq, 𝒜.2 ⟨hsp, hsA⟩⟩⟩
    have mz : N_U A r = {q, s} := by
      symm; apply 𝒤
      · intro y hy; simp only [𝒦, 𝒥] at hy
        rcases hy with hy | hy
        · rw [hy]; exact 𝒝.2 ⟨hqA, hqr, al q r hUqr⟩
        · rw [hy]; exact hsNr
      · rw [𝒲 hsq.symm, hdr]
    have uh : #(am Npq) ≤ 4 := by
      have h1 := ar A p hpA
      have h2 := ar (A.erase p) q (𝒜.2 ⟨hpq.symm, hqA⟩)
      have h3 := ar ((A.erase p).erase q) r
        (𝒜.2 ⟨hqr.symm, 𝒜.2 ⟨hpr.symm, hrA⟩⟩)
      change #(am Npq) + 2 * #(N_U ((A.erase p).erase q) r) = #(am ((A.erase p).erase q)) at h3
      have hq1 : 1 ≤ #(N_U (A.erase p) q) := 𝒧.2
        ⟨r, 𝒝.2 ⟨𝒜.2 ⟨hpr.symm, hrA⟩, hqr.symm, hUqr⟩⟩
      have hr1 : 1 ≤ #(N_U ((A.erase p).erase q) r) := 𝒧.2
        ⟨s, 𝒝.2 ⟨𝒜.2 ⟨hsq, 𝒜.2 ⟨hsp, hsA⟩⟩, hsr, hUrs⟩⟩
      rcases gy with h | h <;> omega
    have hW'_ex : ∃ W' : Fs α, W' ⊆ Npq /\ 4 ≤ #W' /\ ∀ x ∈ W', ∀ y ∈ W', x ≠ y -> isL x y := by
      by_cases h2 : #(am Npq) ≤ 2
      · obtain ⟨W', hW'N, hW'c, hW'L⟩ := gi Npq h2; exact ⟨W', hW'N, by omega, hW'L⟩
      by_cases hd2 : ∃ w ∈ Npq, 2 ≤ #(N_U Npq w)
      · obtain ⟨W', hW'N, hW'c, hW'L⟩ := cq Npq uh hd2
        exact ⟨W', hW'N, by omega, hW'L⟩
      exfalso; push Not at hd2
      have hU4 : #(am Npq) = 4 := by rcases ej Npq with ⟨k, hk⟩; omega
      obtain ⟨⟨a, b⟩, hab_mem⟩ := 𝒧.1 (by omega : 0 < #(am Npq))
      rcases 𝒝.1 hab_mem with ⟨habO, hUab⟩
      rcases 𝒨.1 habO with ⟨haN, hbN, hab⟩
      have lw : (b, a) ∈ am Npq :=
        𝒝.2 ⟨𝒨.2 ⟨hbN, haN, hab.symm⟩, al a b hUab⟩
      let E' := ((am Npq).erase (a, b)).erase (b, a)
      have hE'2 : #E' = 2 := by
        rw [𝒣 (𝒜.2 ⟨fun h => hab (Prod.mk.inj h).1.symm, lw⟩), 𝒣 hab_mem, hU4]
      obtain ⟨⟨c, d⟩, hcd_mem⟩ := 𝒧.1 (by omega : 0 < #E')
      have sl : (c, d) ∈ am Npq := 𝒭 (𝒭 hcd_mem)
      rcases 𝒝.1 sl with ⟨hcdO, hUcd⟩
      rcases 𝒨.1 hcdO with ⟨hcN, hdN, hcd⟩
      have dy : ∀ x ∈ Npq, x ≠ s -> #(N_U A x) = #(N_U Npq x) := fun x hx hxs => by
        congr 1; ext y; simp only [N_U, 𝒝]
        constructor
        · rintro ⟨hyA, hyx, hUxy⟩
          have hyp : y ≠ p := fun h => (h ▸ hUxy) (rs x hx).1
          have hyq : y ≠ q := fun h => (h ▸ hUxy) (rs x hx).2
          have hyr : y ≠ r := fun h => by
            have : x ∈ N_U A r := 𝒝.2 ⟨bt hx, (𝒜.1 hx).1, al x r (h ▸ hUxy)⟩
            rw [mz] at this; simp at this
            rcases this with rfl | rfl
            · exact (𝒜.1 (𝒜.1 hx).2).1 rfl
            · exact hxs rfl
          exact ⟨𝒜.2 ⟨hyr, 𝒜.2 ⟨hyq, 𝒜.2 ⟨hyp, hyA⟩⟩⟩, hyx, hUxy⟩
        · rintro ⟨hyN, hyx, hUxy⟩; exact ⟨bt hyN, hyx, hUxy⟩
      by_cases hsab : s ≠ a /\ s ≠ b
      · rcases jc a (bt haN) b (bt hbN) hab hUab with h | h
        · rw [dy a haN hsab.1.symm] at h; have := hd2 a haN; omega
        · rw [dy b hbN hsab.2.symm] at h; have := hd2 b hbN; omega
      ·
        have hscd : s ≠ c /\ s ≠ d := by
          have h1 : (c, d) ≠ (b, a) := (𝒜.1 hcd_mem).1
          have h2 : (c, d) ≠ (a, b) := (𝒜.1 (𝒜.1 hcd_mem).2).1
          have km : ∀ (x y1 y2 : α), x ∈ Npq -> y1 ∈ Npq -> y2 ∈ Npq ->
              y1 ≠ x -> y2 ≠ x -> isU x y1 -> isU x y2 -> y1 = y2 := fun x y1 y2 hx hy1 hy2 hu1 hu2 hU1 hU2 => by
            by_contra h12
            have be : ({y1, y2} : Fs α) ⊆ N_U Npq x := by
              intro w hw; simp only [𝒦, 𝒥] at hw
              rcases hw with hw | hw
              · rw [hw]; exact 𝒝.2 ⟨hy1, hu1, hU1⟩
              · rw [hw]; exact 𝒝.2 ⟨hy2, hu2, hU2⟩
            have := 𝒱 be; rw [𝒲 h12] at this; have := hd2 x hx; omega
          have hs_or : s = a \/ s = b := by
            by_cases hsa : s = a
            · exact Or.inl hsa
            · right; by_contra hsb; exact hsab ⟨hsa, hsb⟩
          rcases hs_or with hsa | hsb
          · exact ⟨fun h => h2 (by
                have hca : c = a := h.symm.trans hsa
                have hdb : d = b := km c d b hcN hdN hbN hcd.symm (hca ▸ hab.symm) hUcd (hca ▸ hUab)
                rw [hca, hdb]),
              fun h => h1 (by
                have hda : d = a := h.symm.trans hsa
                have hcb : c = b := km d c b hdN hcN hbN hcd (hda ▸ hab.symm) (al c d hUcd) (hda ▸ hUab)
                rw [hcb, hda])⟩
          · exact ⟨fun h => h1 (by
                have hcb : c = b := h.symm.trans hsb
                have hda : d = a := km c d a hcN hdN haN hcd.symm (hcb ▸ hab) hUcd (hcb ▸ al a b hUab)
                rw [hcb, hda]),
              fun h => h2 (by
                have hdb : d = b := h.symm.trans hsb
                have hca : c = a := km d c a hdN hcN haN hcd (hdb ▸ hab) (al c d hUcd) (hdb ▸ al a b hUab)
                rw [hca, hdb])⟩
        rcases jc c (bt hcN) d (bt hdN) hcd hUcd with h | h
        · rw [dy c hcN hscd.1.symm] at h; have := hd2 c hcN; omega
        · rw [dy d hdN hscd.2.symm] at h; have := hd2 d hdN; omega
    rcases hW'_ex with ⟨W', hW'N, hW'4, hW'L⟩
    exact nm p q hpA hqA hpq hUpq W' (hW'N.trans bt)
      (fun h => (𝒜.1 (𝒜.1 (𝒜.1 (hW'N h)).2).2).1 rfl)
      (fun h => (𝒜.1 (𝒜.1 (hW'N h)).2).1 rfl)
      hW'4 hW'L (fun x hx => rs x (hW'N hx))
  by_cases sk : ∃ p ∈ A, #(N_U A p) = 1
  · rcases sk with ⟨p, hpA, hdp⟩
    obtain ⟨q, hqNp⟩ := 𝒧.1 (by omega : 0 < #(N_U A p))
    rcases 𝒝.1 hqNp with ⟨hqA, hqp, hUpq⟩
    have hdq : #(N_U A q) = 2 := (jc p hpA q hqA hqp.symm hUpq).resolve_left (by omega)
    obtain ⟨r, hrNq, hrp⟩ := 𝓉 (by omega : 1 < #(N_U A q)) p
    rcases 𝒝.1 hrNq with ⟨hrA, hrq, hUqr⟩
    by_cases hdr2 : #(N_U A r) = 2
    · exact gw p q r hpA hqA hrA hqp.symm hrq.symm hrp.symm hUpq hUqr hdp hdq hdr2
    ·
      have hdr1 : #(N_U A r) = 1 := by
        have h1 : 1 ≤ #(N_U A r) := 𝒧.2 ⟨q, 𝒝.2 ⟨hqA, hrq.symm, al q r hUqr⟩⟩
        have h2 := ll r hrA; omega
      let Npq := ((A.erase p).erase q).erase r
      have bt : Npq ⊆ A := (𝒯 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))
      have abw : #Npq = 5 := by
        rw [𝒣 (𝒜.2 ⟨hrq, 𝒜.2 ⟨hrp, hrA⟩⟩), 𝒣 (𝒜.2 ⟨hqp, hqA⟩), 𝒣 hpA, hn]
      have fu : N_U A p = {q} := by
        symm; apply 𝒤
        · intro y hy; rw [𝒥.1 hy]; exact hqNp
        · rw [𝓥, hdp]
      have mz : N_U A r = {q} := by
        symm; apply 𝒤
        · intro y hy; rw [𝒥.1 hy]
          exact 𝒝.2 ⟨hqA, hrq.symm, al q r hUqr⟩
        · rw [𝓥, hdr1]
      have gs : N_U A q = {p, r} := by
        symm; apply 𝒤
        · intro y hy; simp only [𝒦, 𝒥] at hy
          rcases hy with hy | hy
          · rw [hy]; exact 𝒝.2 ⟨hpA, hqp.symm, al p q hUpq⟩
          · rw [hy]; exact hrNq
        · rw [𝒲 hrp.symm, hdq]
      have cb : ∀ x ∈ Npq, N_U Npq x = N_U A x := fun x hx => by
        have hxr : x ≠ r := (𝒜.1 hx).1
        have hxq : x ≠ q := (𝒜.1 (𝒜.1 hx).2).1
        have hxp : x ≠ p := (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).1
        have hxA : x ∈ A := bt hx
        ext y; simp only [N_U, 𝒝]
        constructor
        · rintro ⟨hyN, hyx, hUxy⟩; exact ⟨bt hyN, hyx, hUxy⟩
        · rintro ⟨hyA, hyx, hUxy⟩
          have hyp : y ≠ p := fun h => by
            have : x ∈ N_U A p := 𝒝.2 ⟨hxA, hxp, al x p (h ▸ hUxy)⟩
            rw [fu, 𝒥] at this; exact hxq this
          have hyr : y ≠ r := fun h => by
            have : x ∈ N_U A r := 𝒝.2 ⟨hxA, hxr, al x r (h ▸ hUxy)⟩
            rw [mz, 𝒥] at this; exact hxq this
          have hyq : y ≠ q := fun h => by
            have : x ∈ N_U A q := 𝒝.2 ⟨hxA, hxq, al x q (h ▸ hUxy)⟩
            rw [gs] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxr rfl
          exact ⟨𝒜.2 ⟨hyr, 𝒜.2 ⟨hyq, 𝒜.2 ⟨hyp, hyA⟩⟩⟩, hyx, hUxy⟩
      have hNpqU_eq : #(am Npq) + 4 = #(am A) := by
        have h1 := ar A p hpA
        have h2 := ar (A.erase p) q (𝒜.2 ⟨hqp, hqA⟩)
        have h3 := ar ((A.erase p).erase q) r
          (𝒜.2 ⟨hrq, 𝒜.2 ⟨hrp, hrA⟩⟩)
        change #(am Npq) + 2 * #(N_U ((A.erase p).erase q) r) = #(am ((A.erase p).erase q)) at h3
        have hq_Ap : #(N_U (A.erase p) q) = 1 := by
          have heq : N_U (A.erase p) q = {r} := by
            ext y; simp only [N_U, 𝒝, 𝒜, 𝒥]
            constructor
            · rintro ⟨⟨hyp, hyA⟩, hyq, hUqy⟩
              have : y ∈ N_U A q := 𝒝.2 ⟨hyA, hyq, hUqy⟩
              rw [gs] at this; simp at this; exact this.resolve_left hyp
            · rintro rfl; exact ⟨⟨hrp, hrA⟩, hrq, hUqr⟩
          rw [heq, 𝓥]
        have hr_Apq : #(N_U ((A.erase p).erase q) r) = 0 := by
          rw [𝓰, 𝓚]; intro y hy
          rcases 𝒝.1 hy with ⟨hyApq, hyr, hUry⟩
          have hyq : y ≠ q := (𝒜.1 hyApq).1
          have hyA : y ∈ A := (𝒜.1 (𝒜.1 hyApq).2).2
          have : y ∈ N_U A r := 𝒝.2 ⟨hyA, hyr, hUry⟩
          rw [mz, 𝒥] at this; exact hyq this
        omega
      by_cases hN4 : #(am Npq) = 4
      ·
        obtain ⟨⟨a, b⟩, hab_mem⟩ := 𝒧.1 (by omega : 0 < #(am Npq))
        rcases 𝒝.1 hab_mem with ⟨habO, hUab⟩
        rcases 𝒨.1 habO with ⟨haN, hbN, hab⟩
        have adz : ∃ w ∈ Npq, 2 ≤ #(N_U Npq w) := by
          rcases jc a (bt haN) b (bt hbN) hab hUab with h | h
          · exact ⟨a, haN, by rw [cb a haN, h]⟩
          · exact ⟨b, hbN, by rw [cb b hbN, h]⟩
        obtain ⟨W', hW'N, hW'c, hW'L⟩ := cq Npq (by omega) adz
        refine nm p q hpA hqA hqp.symm hUpq W' (hW'N.trans bt)
          (fun h => (𝒜.1 (𝒜.1 (𝒜.1 (hW'N h)).2).2).1 rfl)
          (fun h => (𝒜.1 (𝒜.1 (hW'N h)).2).1 rfl)
          (by omega) hW'L (fun x hx => ?_)
        have hxN := hW'N hx
        have hxr : x ≠ r := (𝒜.1 hxN).1
        have hxq : x ≠ q := (𝒜.1 (𝒜.1 hxN).2).1
        have hxp : x ≠ p := (𝒜.1 (𝒜.1 (𝒜.1 hxN).2).2).1
        constructor
        · by_contra hUxp
          have : x ∈ N_U A p := 𝒝.2 ⟨bt hxN, hxp, al x p hUxp⟩
          rw [fu, 𝒥] at this; exact hxq this
        · by_contra hUxq
          have : x ∈ N_U A q := 𝒝.2 ⟨bt hxN, hxq, al x q hUxq⟩
          rw [gs] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxr rfl
      ·
        have hN6 : #(am Npq) = 6 := by rcases gy with h | h <;> omega
        by_cases hNdeg1 : ∃ p' ∈ Npq, #(N_U A p') = 1
        · rcases hNdeg1 with ⟨p', hp'N, hdp'⟩
          obtain ⟨q', hq'Np'⟩ := 𝒧.1 (by rw [cb p' hp'N, hdp']; omega : 0 < #(N_U Npq p'))
          rcases 𝒝.1 hq'Np' with ⟨hq'N, hq'p', hUp'q'⟩
          have hdq' : #(N_U A q') = 2 := (jc p' (bt hp'N) q' (bt hq'N) hq'p'.symm hUp'q').resolve_left (by omega)
          obtain ⟨r', hr'Nq', hr'p'⟩ := 𝓉 (by rw [cb q' hq'N, hdq']; omega : 1 < #(N_U Npq q')) p'
          rcases 𝒝.1 hr'Nq' with ⟨hr'N, hr'q', hUq'r'⟩
          have hdr'2 : #(N_U A r') = 2 := by
            by_contra ld
            have hdr'1 : #(N_U A r') = 1 := by
              have h1 : 1 ≤ #(N_U A r') := 𝒧.2 ⟨q', 𝒝.2 ⟨bt hq'N, hr'q'.symm, al q' r' hUq'r'⟩⟩
              have h2 := ll r' (bt hr'N); omega
            let R2 := ((Npq.erase p').erase q').erase r'
            have hR2U : #(am R2) = 2 := by
              have h1 := ar Npq p' hp'N
              have h2 := ar (Npq.erase p') q' (𝒜.2 ⟨hq'p', hq'N⟩)
              have h3 := ar ((Npq.erase p').erase q') r'
                (𝒜.2 ⟨hr'q', 𝒜.2 ⟨hr'p', hr'N⟩⟩)
              change #(am R2) + 2 * #(N_U ((Npq.erase p').erase q') r') = #(am ((Npq.erase p').erase q')) at h3
              have hdp'N : #(N_U Npq p') = 1 := by rw [cb p' hp'N, hdp']
              have hdq'N : #(N_U (Npq.erase p') q') = 1 := by
                have hNq' : N_U Npq q' = {p', r'} := by
                  symm; apply 𝒤
                  · intro y hy; simp only [𝒦, 𝒥] at hy
                    rcases hy with hy | hy
                    · rw [hy]; exact 𝒝.2 ⟨hp'N, hq'p'.symm, al p' q' hUp'q'⟩
                    · rw [hy]; exact hr'Nq'
                  · rw [𝒲 hr'p'.symm, cb q' hq'N, hdq']
                have heq : N_U (Npq.erase p') q' = {r'} := by
                  ext y; simp only [N_U, 𝒝, 𝒜, 𝒥]
                  constructor
                  · rintro ⟨⟨hyp, hyN⟩, hyq, hUqy⟩
                    have : y ∈ N_U Npq q' := 𝒝.2 ⟨hyN, hyq, hUqy⟩
                    rw [hNq'] at this; simp at this; exact this.resolve_left hyp
                  · rintro rfl; exact ⟨⟨hr'p', hr'N⟩, hr'q', hUq'r'⟩
                rw [heq, 𝓥]
              have hdr'N : #(N_U ((Npq.erase p').erase q') r') = 0 := by
                have hNr' : N_U Npq r' = {q'} := by
                  symm; apply 𝒤
                  · intro y hy; rw [𝒥.1 hy]
                    exact 𝒝.2 ⟨hq'N, hr'q'.symm, al q' r' hUq'r'⟩
                  · rw [𝓥, cb r' hr'N, hdr'1]
                rw [𝓰, 𝓚]; intro y hy
                rcases 𝒝.1 hy with ⟨hy1, hyr, hUry⟩
                have hyq : y ≠ q' := (𝒜.1 hy1).1
                have hyN : y ∈ Npq := (𝒜.1 (𝒜.1 hy1).2).2
                have : y ∈ N_U Npq r' := 𝒝.2 ⟨hyN, hyr, hUry⟩
                rw [hNr', 𝒥] at this; exact hyq this
              omega
            obtain ⟨⟨x, y⟩, hxy_mem⟩ := 𝒧.1 (by omega : 0 < #(am R2))
            rcases 𝒝.1 hxy_mem with ⟨ok, hUxy⟩
            rcases 𝒨.1 ok with ⟨hxR2, hyR2, hxy⟩
            have hR2c : #R2 = 2 := by
              rw [𝒣 (𝒜.2 ⟨hr'q', 𝒜.2 ⟨hr'p', hr'N⟩⟩), 𝒣 (𝒜.2 ⟨hq'p', hq'N⟩), 𝒣 hp'N, abw]
            have hR2N : R2 ⊆ Npq := (𝒯 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))
            have pz : ∀ z ∈ R2, #(N_U A z) ≤ 1 := fun z hz => by
              have hzN : z ∈ Npq := hR2N hz
              rw [← cb z hzN]
              have be : N_U Npq z ⊆ R2.erase z := by
                intro w hw; rcases 𝒝.1 hw with ⟨hwN, hwz, hUzw⟩
                have hwp' : w ≠ p' := fun h => by
                  have : z ∈ N_U Npq p' := 𝒝.2 ⟨hzN, (𝒜.1 (𝒜.1 (𝒜.1 hz).2).2).1, al z p' (h ▸ hUzw)⟩
                  have hNp' : N_U Npq p' = {q'} := by
                    symm; apply 𝒤
                    · intro u hu; rw [𝒥.1 hu]; exact hq'Np'
                    · rw [𝓥, cb p' hp'N, hdp']
                  rw [hNp', 𝒥] at this
                  exact (𝒜.1 (𝒜.1 hz).2).1 this
                have hwr' : w ≠ r' := fun h => by
                  have : z ∈ N_U Npq r' := 𝒝.2 ⟨hzN, (𝒜.1 hz).1, al z r' (h ▸ hUzw)⟩
                  have hNr' : N_U Npq r' = {q'} := by
                    symm; apply 𝒤
                    · intro u hu; rw [𝒥.1 hu]
                      exact 𝒝.2 ⟨hq'N, hr'q'.symm, al q' r' hUq'r'⟩
                    · rw [𝓥, cb r' hr'N, hdr'1]
                  rw [hNr', 𝒥] at this
                  exact (𝒜.1 (𝒜.1 hz).2).1 this
                have hwq' : w ≠ q' := fun h => by
                  have : z ∈ N_U Npq q' := 𝒝.2 ⟨hzN, (𝒜.1 (𝒜.1 hz).2).1, al z q' (h ▸ hUzw)⟩
                  have hNq' : N_U Npq q' = {p', r'} := by
                    symm; apply 𝒤
                    · intro u hu; simp only [𝒦, 𝒥] at hu
                      rcases hu with hu | hu
                      · rw [hu]; exact 𝒝.2 ⟨hp'N, hq'p'.symm, al p' q' hUp'q'⟩
                      · rw [hu]; exact hr'Nq'
                    · rw [𝒲 hr'p'.symm, cb q' hq'N, hdq']
                  rw [hNq'] at this; simp at this
                  rcases this with rfl | rfl
                  · exact (𝒜.1 (𝒜.1 (𝒜.1 hz).2).2).1 rfl
                  · exact (𝒜.1 hz).1 rfl
                exact 𝒜.2 ⟨hwz, 𝒜.2 ⟨hwr', 𝒜.2 ⟨hwq', 𝒜.2 ⟨hwp', hwN⟩⟩⟩⟩
              have := 𝒱 be; rw [𝒣 hz, hR2c] at this; exact this
            rcases jc x (bt (hR2N hxR2)) y (bt (hR2N hyR2)) hxy hUxy with h | h
            · have := pz x hxR2; omega
            · have := pz y hyR2; omega
          exact gw p' q' r' (bt hp'N) (bt hq'N) (bt hr'N)
            hq'p'.symm hr'q'.symm hr'p'.symm hUp'q' hUq'r' hdp' hdq' hdr'2
        ·
          push Not at hNdeg1
          obtain ⟨⟨p', q'⟩, hp'q'⟩ := 𝒧.1 (by omega : 0 < #(am Npq))
          rcases 𝒝.1 hp'q' with ⟨hp'q'O, hUp'q'⟩
          rcases 𝒨.1 hp'q'O with ⟨hp'N, hq'N, hp'q'ne⟩
          have eh : ∀ x ∈ Npq, #(N_U Npq x) = 0 \/ #(N_U Npq x) = 2 := fun x hx => by
            have h2 : #(N_U Npq x) ≤ 2 := by rw [cb x hx]; exact ll x (bt hx)
            have eu : #(N_U Npq x) ≠ 1 := by rw [cb x hx]; exact hNdeg1 x hx
            omega
          have hdp'2 : #(N_U Npq p') = 2 := (eh p' hp'N).resolve_left (by
            have : 0 < #(N_U Npq p') := 𝒧.2 ⟨q', 𝒝.2 ⟨hq'N, hp'q'ne.symm, hUp'q'⟩⟩; omega)
          have hdq'2 : #(N_U Npq q') = 2 := (eh q' hq'N).resolve_left (by
            have : 0 < #(N_U Npq q') := 𝒧.2 ⟨p', 𝒝.2 ⟨hp'N, hp'q'ne, al p' q' hUp'q'⟩⟩; omega)
          obtain ⟨r', hr'Np', hr'q'⟩ := 𝓉 (by omega : 1 < #(N_U Npq p')) q'
          rcases 𝒝.1 hr'Np' with ⟨hr'N, hr'p', hUp'r'⟩
          have hdr'2 : #(N_U Npq r') = 2 := (eh r' hr'N).resolve_left (by
            have : 0 < #(N_U Npq r') := 𝒧.2 ⟨p', 𝒝.2 ⟨hp'N, hr'p'.symm, al p' r' hUp'r'⟩⟩; omega)
          have sh : ∀ x ∈ Npq, x ≠ p' -> x ≠ q' -> x ≠ r' -> #(N_U Npq x) = 0 := by
            intro x hx hxp' hxq' hxr'
            have bk := jn Npq
            have be : ({p', q', r', x} : Fs α) ⊆ Npq := by
              intro z hz; simp only [𝒦, 𝒥] at hz
              rcases hz with rfl | rfl | rfl | rfl <;> assumption
            have hle := 𝔎 be (f := fun z => #(N_U Npq z))
            rw [𝒾 (by simp [hp'q'ne, hr'p'.symm, hxp'.symm]), 𝒾 (by simp [hr'q'.symm, hxq'.symm]), 𝒪 hxr'.symm, hdp'2, hdq'2, hdr'2] at hle
            omega
          have hp'q'r'_closed : ∀ x ∈ A, x ≠ p' -> x ≠ q' -> x ≠ r' -> isL x p' /\ isL x q' := by
            intro x hxA hxp' hxq' hxr'
            have md : ∀ z ∈ Npq, z = p' \/ z = q' -> ¬ isU z x := fun z hzN hz hUzx => by
              have hxN : x ∈ Npq := by
                have : x ∈ N_U A z := 𝒝.2 ⟨hxA, by rcases hz with rfl | rfl <;> [exact hxp'; exact hxq'], hUzx⟩
                rw [← cb z hzN] at this
                exact (𝒝.1 this).1
              have hdx0 := sh x hxN hxp' hxq' hxr'
              have : 0 < #(N_U Npq x) := 𝒧.2 ⟨z, 𝒝.2
                ⟨hzN, by rcases hz with rfl | rfl <;> [exact hxp'.symm; exact hxq'.symm], al z x hUzx⟩⟩
              omega
            exact ⟨by by_contra h; exact md p' hp'N (Or.inl rfl) (al x p' h),
              by by_contra h; exact md q' hq'N (Or.inr rfl) (al x q' h)⟩
          let W' := (((A.erase p').erase q').erase r').erase q
          have jv : q ≠ p' /\ q ≠ q' /\ q ≠ r' := by
            refine ⟨fun h => (𝒜.1 (𝒜.1 hp'N).2).1 h.symm,
              fun h => (𝒜.1 (𝒜.1 hq'N).2).1 h.symm,
              fun h => (𝒜.1 (𝒜.1 hr'N).2).1 h.symm⟩
          have hW'c : #W' = 4 := by
            rw [𝒣 (𝒜.2 ⟨jv.2.2, 𝒜.2 ⟨jv.2.1,
                  𝒜.2 ⟨jv.1, hqA⟩⟩⟩), 𝒣 (𝒜.2 ⟨hr'q', 𝒜.2 ⟨hr'p', bt hr'N⟩⟩), 𝒣 (𝒜.2 ⟨hp'q'ne.symm, bt hq'N⟩), 𝒣 (bt hp'N), hn]
          refine nm p' q' (bt hp'N) (bt hq'N) hp'q'ne hUp'q' W'
            ((𝒯 _ _).trans ((𝒯 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))))
            (fun h => (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 h).2).2).2).1 rfl)
            (fun h => (𝒜.1 (𝒜.1 (𝒜.1 h).2).2).1 rfl)
            (by omega) ?_ ?_
          · intro x hx y hy hxy
            have hxq : x ≠ q := (𝒜.1 hx).1
            have hxr' : x ≠ r' := (𝒜.1 (𝒜.1 hx).2).1
            have hxq' : x ≠ q' := (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).1
            have hxp' : x ≠ p' := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).2).1
            have hxA : x ∈ A := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).2).2
            have hyq : y ≠ q := (𝒜.1 hy).1
            have hyA : y ∈ A := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hy).2).2).2).2
            by_contra hUxy
            by_cases hxp : x = p
            · subst hxp; have : y ∈ N_U A x := 𝒝.2 ⟨hyA, hxy.symm, hUxy⟩
              rw [fu, 𝒥] at this; exact hyq this
            by_cases hxr : x = r
            · subst hxr; have : y ∈ N_U A x := 𝒝.2 ⟨hyA, hxy.symm, hUxy⟩
              rw [mz, 𝒥] at this; exact hyq this
            have hxN : x ∈ Npq := 𝒜.2 ⟨hxr, 𝒜.2 ⟨hxq, 𝒜.2 ⟨hxp, hxA⟩⟩⟩
            have hdx0 := sh x hxN hxp' hxq' hxr'
            have : 0 < #(N_U Npq x) := by
              rw [cb x hxN]
              exact 𝒧.2 ⟨y, 𝒝.2 ⟨hyA, hxy.symm, hUxy⟩⟩
            omega
          · intro x hx
            have hxr' : x ≠ r' := (𝒜.1 (𝒜.1 hx).2).1
            have hxq' : x ≠ q' := (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).1
            have hxp' : x ≠ p' := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).2).1
            have hxA : x ∈ A := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).2).2
            exact hp'q'r'_closed x hxA hxp' hxq' hxr'
  ·
    push Not at sk
    have eh : ∀ x ∈ A, #(N_U A x) = 0 \/ #(N_U A x) = 2 := fun x hx => by
      have h2 := ll x hx; have h1 := sk x hx; omega
    obtain ⟨⟨p, q⟩, hpq_mem⟩ := 𝒧.1 (by rcases gy with h | h <;> omega : 0 < #(am A))
    rcases 𝒝.1 hpq_mem with ⟨wd, hUpq⟩
    rcases 𝒨.1 wd with ⟨hpA, hqA, hpq⟩
    have zu : #(N_U A p) = 2 := (eh p hpA).resolve_left (by
      have : 0 < #(N_U A p) := 𝒧.2 ⟨q, 𝒝.2 ⟨hqA, hpq.symm, hUpq⟩⟩; omega)
    have zt : #(N_U A q) = 2 := (eh q hqA).resolve_left (by
      have : 0 < #(N_U A q) := 𝒧.2 ⟨p, 𝒝.2 ⟨hpA, hpq, al p q hUpq⟩⟩; omega)
    obtain ⟨a, haNp, haq⟩ := 𝓉 (by omega : 1 < #(N_U A p)) q
    rcases 𝒝.1 haNp with ⟨haA, hap, hUpa⟩
    obtain ⟨b, hbNq, hbp⟩ := 𝓉 (by omega : 1 < #(N_U A q)) p
    rcases 𝒝.1 hbNq with ⟨hbA, hbq, hUqb⟩
    have ael : #(N_U A a) = 2 := (eh a haA).resolve_left (by
      have : 0 < #(N_U A a) := 𝒧.2 ⟨p, 𝒝.2 ⟨hpA, hap.symm, al p a hUpa⟩⟩; omega)
    have hdb2 : #(N_U A b) = 2 := (eh b hbA).resolve_left (by
      have : 0 < #(N_U A b) := 𝒧.2 ⟨q, 𝒝.2 ⟨hqA, hbq.symm, al q b hUqb⟩⟩; omega)
    by_cases hab : a = b
    ·
      exfalso; subst hab
      have fu : N_U A p = {q, a} := by
        symm; apply 𝒤
        · intro y hy; simp only [𝒦, 𝒥] at hy
          rcases hy with rfl | rfl
          · exact 𝒝.2 ⟨hqA, hpq.symm, hUpq⟩
          · exact haNp
        · rw [𝒲 haq.symm, zu]
      have gs : N_U A q = {p, a} := by
        symm; apply 𝒤
        · intro y hy; simp only [𝒦, 𝒥] at hy
          rcases hy with hy | hy
          · rw [hy]; exact 𝒝.2 ⟨hpA, hpq, al p q hUpq⟩
          · rw [hy]; exact hbNq
        · rw [𝒲 hap.symm, zt]
      have hNa_eq : N_U A a = {p, q} := by
        symm; apply 𝒤
        · intro y hy; simp only [𝒦, 𝒥] at hy
          rcases hy with hy | hy
          · rw [hy]; exact 𝒝.2 ⟨hpA, hap.symm, al p a hUpa⟩
          · rw [hy]; exact 𝒝.2 ⟨hqA, haq.symm, al q a hUqb⟩
        · rw [𝒲 hpq, ael]
      let R5 := ((A.erase p).erase q).erase a
      have py : R5 ⊆ A := (𝒯 _ _).trans ((𝒯 _ _).trans (𝒯 _ _))
      have mh := jn A
      have fs : ∑ x ∈ A, #(N_U A x) = #(N_U A p) + #(N_U A q) + #(N_U A a) + ∑ x ∈ R5, #(N_U A x) := by
        rw [← 𝓨 A (fun z => #(N_U A z)) hpA,
          ← 𝓨 (A.erase p) (fun z => #(N_U A z)) (𝒜.2 ⟨hpq.symm, hqA⟩),
          ← 𝓨 ((A.erase p).erase q) (fun z => #(N_U A z)) (𝒜.2 ⟨haq, 𝒜.2 ⟨hap, haA⟩⟩)]
        ring
      have hsumR5_pos : 0 < ∑ x ∈ R5, #(N_U A x) := by rcases gy with h | h <;> omega
      have hsumR5_le4 : ∑ x ∈ R5, #(N_U A x) ≤ 4 := by rcases gy with h | h <;> omega
      obtain ⟨x, hxR5, hdx_pos⟩ := 𝖃 (by omega : ∑ x ∈ R5, #(N_U A x) ≠ 0)
      have aeb : #(N_U A x) = 2 := (eh x (py hxR5)).resolve_left hdx_pos
      have su : N_U A x ⊆ R5 := fun y hy => by
        rcases 𝒝.1 hy with ⟨hyA, hyx, hUxy⟩
        have hyp : y ≠ p := fun h => by
          have : x ∈ N_U A p := 𝒝.2 ⟨py hxR5, (𝒜.1 (𝒜.1 (𝒜.1 hxR5).2).2).1, al x p (h ▸ hUxy)⟩
          rw [fu] at this; simp at this
          rcases this with rfl | rfl
          · exact (𝒜.1 (𝒜.1 hxR5).2).1 rfl
          · exact (𝒜.1 hxR5).1 rfl
        have hyq : y ≠ q := fun h => by
          have : x ∈ N_U A q := 𝒝.2 ⟨py hxR5, (𝒜.1 (𝒜.1 hxR5).2).1, al x q (h ▸ hUxy)⟩
          rw [gs] at this; simp at this
          rcases this with rfl | rfl
          · exact (𝒜.1 (𝒜.1 (𝒜.1 hxR5).2).2).1 rfl
          · exact (𝒜.1 hxR5).1 rfl
        have hya : y ≠ a := fun h => by
          have : x ∈ N_U A a := 𝒝.2 ⟨py hxR5, (𝒜.1 hxR5).1, al x a (h ▸ hUxy)⟩
          rw [hNa_eq] at this; simp at this
          rcases this with rfl | rfl
          · exact (𝒜.1 (𝒜.1 (𝒜.1 hxR5).2).2).1 rfl
          · exact (𝒜.1 (𝒜.1 hxR5).2).1 rfl
        exact 𝒜.2 ⟨hya, 𝒜.2 ⟨hyq, 𝒜.2 ⟨hyp, hyA⟩⟩⟩
      obtain ⟨y1, hy1, y2, hy2, acn⟩ := 𝒺.1 (by omega : 1 < #(N_U A x))
      have hy1R5 := su hy1; have hy2R5 := su hy2
      have hy1x : y1 ≠ x := (𝒝.1 hy1).2.1
      have hy2x : y2 ≠ x := (𝒝.1 hy2).2.1
      have hdy1 : #(N_U A y1) = 2 := (eh y1 (py hy1R5)).resolve_left (by
        have : 0 < #(N_U A y1) := 𝒧.2 ⟨x, 𝒝.2 ⟨py hxR5, hy1x.symm, al x y1 (𝒝.1 hy1).2.2⟩⟩; omega)
      have aea : #(N_U A y2) = 2 := (eh y2 (py hy2R5)).resolve_left (by
        have : 0 < #(N_U A y2) := 𝒧.2 ⟨x, 𝒝.2 ⟨py hxR5, hy2x.symm, al x y2 (𝒝.1 hy2).2.2⟩⟩; omega)
      have vt : ({x, y1, y2} : Fs α) ⊆ R5 := by
        intro z hz; simp only [𝒦, 𝒥] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle := 𝔎 vt (f := fun z => #(N_U A z))
      rw [𝒾 (by simp [hy1x.symm, hy2x.symm]), 𝒪 acn, aeb, hdy1, aea] at hle
      omega
    ·
      have fu : N_U A p = {q, a} := by
        symm; apply 𝒤
        · intro y hy; simp only [𝒦, 𝒥] at hy
          rcases hy with rfl | rfl
          · exact 𝒝.2 ⟨hqA, hpq.symm, hUpq⟩
          · exact haNp
        · rw [𝒲 haq.symm, zu]
      have gs : N_U A q = {p, b} := by
        symm; apply 𝒤
        · intro y hy; simp only [𝒦, 𝒥] at hy
          rcases hy with hy | hy
          · rw [hy]; exact 𝒝.2 ⟨hpA, hpq, al p q hUpq⟩
          · rw [hy]; exact hbNq
        · rw [𝒲 hbp.symm, zt]
      let W' := (((A.erase p).erase q).erase a).erase b
      have hW'A : W' ⊆ A := (𝒯 _ _).trans ((𝒯 _ _).trans
        ((𝒯 _ _).trans (𝒯 _ _)))
      have hW'c : #W' = 4 := by
        rw [𝒣 (𝒜.2 ⟨Ne.symm hab, 𝒜.2 ⟨hbq, 𝒜.2 ⟨hbp, hbA⟩⟩⟩), 𝒣 (𝒜.2 ⟨haq, 𝒜.2 ⟨hap, haA⟩⟩), 𝒣 (𝒜.2 ⟨hpq.symm, hqA⟩), 𝒣 hpA, hn]
      have hW'Lpq : ∀ x ∈ W', isL x p /\ isL x q := fun x hx => by
        have hxb : x ≠ b := (𝒜.1 hx).1
        have hxa : x ≠ a := (𝒜.1 (𝒜.1 hx).2).1
        have hxq : x ≠ q := (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).1
        have hxp : x ≠ p := (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 hx).2).2).2).1
        constructor
        · by_contra hUxp
          have : x ∈ N_U A p := 𝒝.2 ⟨hW'A hx, hxp, al x p hUxp⟩
          rw [fu] at this; simp at this; rcases this with rfl | rfl; exact hxq rfl; exact hxa rfl
        · by_contra hUxq
          have : x ∈ N_U A q := 𝒝.2 ⟨hW'A hx, hxq, al x q hUxq⟩
          rw [gs] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxb rfl
      have hW'0 : #(am W') = 0 := by
        have mh := jn A
        have fs : ∑ x ∈ A, #(N_U A x) =
            #(N_U A p) + #(N_U A q) + #(N_U A a) + #(N_U A b) + ∑ x ∈ W', #(N_U A x) := by
          rw [← 𝓨 A (fun z => #(N_U A z)) hpA,
            ← 𝓨 (A.erase p) (fun z => #(N_U A z)) (𝒜.2 ⟨hpq.symm, hqA⟩),
            ← 𝓨 ((A.erase p).erase q) (fun z => #(N_U A z)) (𝒜.2 ⟨haq, 𝒜.2 ⟨hap, haA⟩⟩),
            ← 𝓨 (((A.erase p).erase q).erase a) (fun z => #(N_U A z))
              (𝒜.2 ⟨Ne.symm hab, 𝒜.2 ⟨hbq, 𝒜.2 ⟨hbp, hbA⟩⟩⟩)]
          ring
        have hsumW'_le2 : ∑ x ∈ W', #(N_U A x) ≤ 2 := by rcases gy with h | h <;> omega
        by_contra we
        obtain ⟨⟨x, y⟩, hxy_mem⟩ := 𝒧.1 (by omega : 0 < #(am W'))
        rcases 𝒝.1 hxy_mem with ⟨ok, hUxy⟩
        rcases 𝒨.1 ok with ⟨hxW', hyW', hxy⟩
        have aeb : #(N_U A x) = 2 := (eh x (hW'A hxW')).resolve_left (by
          have : 0 < #(N_U A x) := 𝒧.2 ⟨y, 𝒝.2 ⟨hW'A hyW', hxy.symm, hUxy⟩⟩; omega)
        have aea : #(N_U A y) = 2 := (eh y (hW'A hyW')).resolve_left (by
          have : 0 < #(N_U A y) := 𝒧.2 ⟨x, 𝒝.2 ⟨hW'A hxW', hxy, al x y hUxy⟩⟩; omega)
        have hsub2 : ({x, y} : Fs α) ⊆ W' := by
          intro z hz; simp only [𝒦, 𝒥] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := 𝔎 hsub2 (f := fun z => #(N_U A z))
        rw [𝒪 hxy, aeb, aea] at hle
        omega
      exact nm p q hpA hqA hpq hUpq W' hW'A
        (fun h => (𝒜.1 (𝒜.1 (𝒜.1 (𝒜.1 h).2).2).2).1 rfl)
        (fun h => (𝒜.1 (𝒜.1 (𝒜.1 h).2).2).1 rfl)
        (by omega) (bn W' hW'0) hW'Lpq
lemma ys {N : ℕ} (ae : N % 2 = 1) {A : Fs (Zm N)}
    (hv : IsValidMod A) (hn : #A = 8) : 2 ^ 8 ≤ N + 1 := by
  classical
  rcases jk ae hv (by omega) with hU0 | hU8
  · have := hl ae hv (by omega) hU0
    rwa [hn] at this
  · set Uo := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    by_cases h12 : 12 ≤ Uo
    · exact da ae hv hn (by omega)
    · have gy : Uo = 8 \/ Uo = 10 := by
        rcases kb ae A with ⟨U, hUe⟩
        change Uo = U + U at hUe
        rw [hn] at hU8
        omega
      let isL : Zm N -> Zm N -> Prop := fun x y => ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v
      rcases lt A isL (fun _ _ h => bj h) hn gy with
        ⟨v, hvA, hW0L⟩ |
        ⟨p, hpA, q, hqA, hpq, jw, W', hW'A, hpW, hqW, hW'4, hW'L, hW'pq⟩ |
        ⟨u, hu, v, hvA, p1, hp1, q1, hq1, p2, hp2, q2, hq2,
         huv, jq, et, kf, dr, hvp1, gp, hvp2, jj,
         hp1q1, hp1p2, hp1q2, hq1p2, hq1q2, hp2q2, hU1, hU2, hL_other⟩
      · exact nk ae hv hn (by rw [hn] at hU8; exact hU8) hvA hW0L
      · exact absurd (qk ae hv hn hW'A hW'4 hpA hqA hpq hpW hqW jw hW'L hW'pq) id
      · exact absurd (qj ae hv hu hvA hp1 hq1 hp2 hq2
          huv jq et kf dr hvp1 gp hvp2 jj
          hp1q1 hp1p2 hp1q2 hq1p2 hq1q2 hp2q2 hU1 hU2 hL_other) id
lemma isValidMod_subset {N : ℕ} {A B : Fs (Zm N)} (hBA : B ⊆ A) (hA : IsValidMod A) :
    IsValidMod B := by
  classical
  intro m hsize bk b hb
  have h1 : ∑ a ∈ A, (if a ∈ B then m a else 1) = #A := by
    rw [← 𝔰 hBA]
    have e1 : ∑ a ∈ A \ B, (if a ∈ B then m a else 1) = #(A \ B) := by
      rw [𝖌]
      refine 𝒸 rfl fun a ha => ?_
      rw [if_neg (𝓍.1 ha).2]
    have e2 : ∑ a ∈ B, (if a ∈ B then m a else 1) = #B := by
      rw [← hsize]
      refine 𝒸 rfl fun a ha => ?_
      rw [if_pos ha]
    rw [e1, e2, 𝖈 hBA]
  have h2 : ∑ a ∈ A, (((if a ∈ B then m a else 1 : ℕ) : Zm N)) * a = ∑ a ∈ A, a := by
    rw [← 𝔰 hBA, ← 𝔰 hBA (f := fun a => a)]
    have e1 : ∑ a ∈ A \ B, (((if a ∈ B then m a else 1 : ℕ) : Zm N)) * a = ∑ a ∈ A \ B, a := by
      refine 𝒸 rfl fun a ha => ?_
      rw [if_neg (𝓍.1 ha).2, 𝕬, one_mul]
    have e2 : ∑ a ∈ B, (((if a ∈ B then m a else 1 : ℕ) : Zm N)) * a = ∑ a ∈ B, a := by
      rw [← bk]
      refine 𝒸 rfl fun a ha => ?_
      rw [if_pos ha]
    rw [e1, e2]
  have key := hA (fun a => if a ∈ B then m a else 1) h1 h2 b (hBA hb)
  simpa [hb] using key
lemma mt {M : ℕ} (hM : 0 < M) (C : Fs (Zm (2 * M))) (p : ℕ)
    (hp : ∀ a ∈ C, a.val % 2 = p) (hC : IsValidMod C) :
    #(C.image fun a => ((a.val / 2 : ℕ) : Zm M)) = #C /\
      IsValidMod (C.image fun a => ((a.val / 2 : ℕ) : Zm M)) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  have fl : 𝒼 (fun a : Zm (2 * M) => ((a.val / 2 : ℕ) : Zm M)) (C : Set (Zm (2 * M))) := by
    intro a ha b hb hab
    have ha : a ∈ C := ha
    have hb : b ∈ C := hb
    have hab : ((a.val / 2 : ℕ) : Zm M) = ((b.val / 2 : ℕ) : Zm M) := hab
    have ha2 : a.val / 2 < M := by have := 𝔋 a; omega
    have hb2 : b.val / 2 < M := by have := 𝔋 b; omega
    have hq : a.val / 2 = b.val / 2 := by
      have h := (𝔸 _ _ _).1 hab
      rwa [𝔊 ha2, 𝔊 hb2] at h
    apply 𝓠
    have h1 := hp a ha
    have h2 := hp b hb
    omega
  refine ⟨𝒷 fl, ?_⟩
  intro m' hsize bk c' hc'
  obtain ⟨a₀, ha₀, rfl⟩ := 𝒡.1 hc'
  rw [𝓇 fl, 𝒷 fl] at hsize
  rw [𝓇 fl, 𝓇 fl] at bk
  have hS : (∑ a ∈ C, m' ((a.val / 2 : ℕ) : Zm M) * (a.val / 2)) ≡ (∑ a ∈ C, a.val / 2) [MOD M] := by
    rw [← 𝓿]
    push_cast
    exact bk
  have tg : ∀ a ∈ C, a = ((2 * (a.val / 2) + p : ℕ) : Zm (2 * M)) := by
    intro a ha
    have h1 := hp a ha
    have h2 : 2 * (a.val / 2) + p = a.val := by omega
    rw [h2, 𝓘]
  have key := hC (fun a => m' ((a.val / 2 : ℕ) : Zm M)) hsize ?_ a₀ ha₀
  · exact key
  · have hL : ∑ a ∈ C, ((m' ((a.val / 2 : ℕ) : Zm M) : ℕ) : Zm (2 * M)) * a
        = ((∑ a ∈ C, m' ((a.val / 2 : ℕ) : Zm M) * (2 * (a.val / 2) + p) : ℕ) : Zm (2 * M)) := by
      rw [𝔤]
      refine 𝒸 rfl fun a ha => ?_
      rw [𝕊]
      congr 1
      exact tg a ha
    have hR : ∑ a ∈ C, a = ((∑ a ∈ C, (2 * (a.val / 2) + p) : ℕ) : Zm (2 * M)) := by
      rw [𝔤]
      exact 𝒸 rfl fun a ha => tg a ha
    rw [hL, hR, 𝓿]
    have e1 : ∑ a ∈ C, m' ((a.val / 2 : ℕ) : Zm M) * (2 * (a.val / 2) + p)
        = 2 * (∑ a ∈ C, m' ((a.val / 2 : ℕ) : Zm M) * (a.val / 2)) + p * #C := by
      rw [← hsize, 𝓮, 𝓮, ← 𝒴]
      refine 𝒸 rfl fun a _ => ?_
      ring
    have e2 : ∑ a ∈ C, (2 * (a.val / 2) + p) = 2 * (∑ a ∈ C, a.val / 2) + p * #C := by
      rw [𝒴, ← 𝓮, 𝒵, smul_eq_mul, mul_comm p]
    rw [e1, e2]
    exact (𝕁 2 hS).add_right _
lemma iu {N : ℕ} {A : Fs (Zm N)} {z : Zm N}
    (hz : z ∈ A) (hA : IsValidMod A) :
    𝒼 (fun B : Fs (Zm N) => ∑ a ∈ B, (a - z))
      (↑(A.erase z).powerset : Set (Fs (Zm N))) := by
  classical
  intro B hB C hC heq
  wlog dp : #B ≤ #C generalizing B C
  · exact (this hC hB heq.symm (by omega)).symm
  have hB : B ⊆ A.erase z := mem_powerset.mp hB
  have hC : C ⊆ A.erase z := mem_powerset.mp hC
  change ∑ a ∈ B, (a - z) = ∑ a ∈ C, (a - z) at heq
  let q (T : Fs (Zm N)) (a : Zm N) : ℕ := if a ∈ T then 1 else 0
  let e (a : Zm N) : ℕ := if a = z then #C - #B else 0
  let m (a : Zm N) : ℕ := (1 - q C a) + q B a + e a
  have hp (a) : m a + q C a = 1 + q B a + e a := by
    by_cases ha : a ∈ C <;> simp [m, q, ha, add_left_comm, add_comm]
  have hq (T : Fs (Zm N)) (hTA : T ⊆ A) : ∑ a ∈ A, q T a = #T := by
    calc
      _ = ∑ a ∈ T, q T a := (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = #T := by simp [q]
  have he : ∑ a ∈ A, e a = #C - #B := by
    rw [sum_eq_single_of_mem z hz (fun a _ h => by simp [e, h])]
    simp [e]
  have hn : ∑ a ∈ A, m a = #A := by
    have h := sum_congr (s₁ := A) rfl (fun a _ => hp a)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
    rw [hq C (hC.trans (erase_subset _ _)), hq B (hB.trans (erase_subset _ _)), he] at h
    omega
  have sc (T : Fs (Zm N)) (hTA : T ⊆ A) :
      ∑ a ∈ A, (q T a : Zm N) * (a - z) = ∑ a ∈ T, (a - z) := by
    calc
      _ = ∑ a ∈ T, (q T a : Zm N) * (a - z) :=
        (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = _ := sum_congr rfl (fun a h => by simp [q, h])
  have hew : ∑ a ∈ A, (e a : Zm N) * (a - z) = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases h : a = z <;> simp [e, h]
  have mj : ∑ a ∈ A, (m a : Zm N) * (a - z) = ∑ a ∈ A, (a - z) := by
    have h := sum_congr (s₁ := A) rfl
      (fun a _ => congrArg (fun k : ℕ => (k : Zm N) * (a - z)) (hp a))
    push_cast at h
    simp only [add_mul, sum_add_distrib, one_mul] at h
    rw [sc C (hC.trans (erase_subset _ _)), sc B (hB.trans (erase_subset _ _)),
      hew, add_zero, heq] at h
    exact add_right_cancel h
  have hw : ∑ a ∈ A, (m a : Zm N) * a = ∑ a ∈ A, a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← 𝔤, hn, sum_const,
      nsmul_eq_mul] at mj
    exact sub_left_inj.mp mj
  have ri := hA m hn hw
  ext a
  by_cases hb : a ∈ B <;> by_cases hc : a ∈ C
  · simp [hb, hc]
  · have hA' := mem_of_mem_erase (hB hb)
    have hne := ne_of_mem_erase (hB hb)
    have hh := ri a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · have hA' := mem_of_mem_erase (hC hc)
    have hne := ne_of_mem_erase (hC hc)
    have hh := ri a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · simp [hb, hc]
theorem halves (M : ℕ) (hM : 0<M) (x : Zm (2*M)) :
    2*x=0 ↔ x=0 \/ x=(M : Zm (2*M)) := by
  letI : NeZero (2*M) := ⟨by omega⟩
  have hh : (M : Zm (2*M)).val = M := 𝔪 (by omega)
  rw [show 2*x=0 ↔ -x=x by rw [neg_eq_iff_add_eq_zero,two_mul x],𝖒]
  constructor
  · rintro (e|e)
    · exact Or.inl e
    · right; apply 𝓠 (n := 2*M); omega
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by omega)
def halfMap (M : ℕ) : Zm (2*M) →+* Zm M := 𝓼 (dvd_mul_left M 2) _
theorem project_kernel (M : ℕ) (hM : 0 < M) (x : Zm (2*M)) :
    𝓼 (show M ∣ 2*M by exact dvd_mul_left _ _) (Zm M) x = 0 ->
      x=0 \/ x=(M : Zm (2*M)) := by
  letI : NeZero (2*M) := ⟨by omega⟩
  intro eqn
  have tg : (x.val : Zm M) = 0 := by
    have e := congrArg (𝓼 (show M ∣ 2*M by exact dvd_mul_left _ _) (Zm M))
      (𝓘 x)
    rw [map_natCast] at e
    exact e.trans eqn
  obtain ⟨j,hj⟩ := (𝓦 _ _).mp tg
  have yu := 𝔋 x
  have small : j < 2 := by by_contra! h; nlinarith
  rcases (show j=0 \/ j=1 by omega) with rfl|rfl
  · left; exact (𝕠 x).mp (by simpa using hj)
  · right; apply 𝓠 (n := 2*M)
    rw [𝔪 (by omega)]; simpa using hj
theorem merge_pair (M : ℕ) (hM : 0<M) (A : Fs (Zm (2*M)))
    (zA : 0∈A) (tA : (M : Zm (2*M)) ∈ A) (valid : IsValidMod A) :
    ∃ B : Fs (Zm M), #B=#A-1 /\ B=(A.erase (M : Zm (2*M))).image (halfMap M) /\
      𝒼 (halfMap M) (A.erase (M : Zm (2*M)) : Fs (Zm (2*M))) /\ IsValidMod B := by
  classical
  letI : NeZero (2*M) := ⟨by omega⟩
  let t : Zm (2*M) := M
  let f := halfMap M
  let E := A.erase t
  have tne : t ≠ 0 := by
    have val : t.val=M := 𝔪 (by omega)
    intro he; rw [he,𝕧] at val; omega
  have htA : t∈A := tA
  have size : #E=#A-1 := 𝒣 tA
  have inj : 𝒼 f (E : Set (Zm (2*M))) := by
    intro x hx y hy e
    by_contra ne
    have xy := ((project_kernel M hM (x-y)) (by change f (x-y)=0; rw [map_sub,e,sub_self])).resolve_left (sub_ne_zero.mpr ne)
    have hx0 : x≠0 := by
      rintro rfl
      have hyf : f y=0 := by rw [← e,map_zero]
      exact (project_kernel M hM y hyf).elim (fun he => ne he.symm) (𝓺 hy)
    have hy0 : y≠0 := by
      rintro rfl
      have hxf : f x=0 := by rw [e,map_zero]
      exact (project_kernel M hM x hxf).elim ne (𝓺 hx)
    let D := A.erase 0
    have it : t∈D := 𝒜.mpr ⟨tne,tA⟩
    have ix : x∈D := 𝒜.mpr ⟨hx0,𝒭 hx⟩
    have iy : y∈D := 𝒜.mpr ⟨hy0,𝒭 hy⟩
    have hty : t≠y := Ne.symm (𝓺 hy)
    have sp : ({t,y} : Fs _) ⊆ D := by
      intro u hu; simp only [𝒦,𝒥] at hu
      rcases hu with rfl|rfl <;> assumption
    have ul := iu zA valid (𝔍.mpr sp)
      (𝔍.mpr (𝕹.mpr ix))
      (by simpa [hty] using (show t+y=x by linear_combination -xy))
    have := congrArg 𝖍 ul
    simp [hty] at this
  refine ⟨E.image f,(𝒷 inj).trans size,rfl,inj,?_⟩
  intro m cnt sum u hu
  obtain ⟨x,hx,rfl⟩ := 𝒡.mp hu
  rw [𝓇 inj,𝒷 inj] at cnt
  rw [𝓇 inj,𝓇 inj] at sum
  let w (a : Zm (2*M)) := if a=t then 0 else m (f a)
  have wt : w t=0 := by simp [w]
  have wE (a : Zm (2*M)) (ha : a∈E) : w a=m (f a) := if_neg (𝓺 ha)
  have wc : (∑ a∈A,w a)=#E := by
    rw [← 𝔧 _ _ htA,wt,add_zero]
    exact (𝒸 rfl wE).trans cnt
  have ws : (∑ a∈A,(w a : Zm (2*M))*a) = ∑ a∈E,(m (f a) : Zm (2*M))*a := by
    rw [← 𝔧 _ _ htA,wt,𝕪,zero_mul,add_zero]
    exact 𝒸 rfl (fun a ha => by rw [wE a ha])
  let yn := (∑ a∈A,(w a : Zm (2*M))*a) - ∑ a∈E,a
  have fd : f yn = 0 := by
    dsimp only [yn]; rw [ws,map_sub,map_sum,map_sum]
    simp only [map_mul,map_natCast,sum,sub_self]
  have jp (b : Zm (2*M)) (hb : b∈A) (eqn : yn+b=t) :
      ∀ a∈A,w a + (if a=b then 1 else 0) = 1 := by
    apply valid
    · rw [𝒴,wc]
      have we := 𝒧.mpr (show A.Nonempty from ⟨0,zA⟩)
      simp only [𝕔,hb,if_true,size]; omega
    · simp only [𝕌,add_mul,𝒴,Nat.cast_ite,𝕬, 𝕪,ite_mul,one_mul,zero_mul,𝕔,hb,if_true]
      have hfull : (∑ a∈E,a)+t = ∑ a∈A,a := 𝔧 _ _ tA
      dsimp only [yn] at eqn
      linear_combination eqn+hfull
  rcases project_kernel M hM yn fd with eq0|eqt
  · have all := jp t tA (by rw [eq0,zero_add])
    have hxne := 𝓺 hx
    simpa [w,hx,hxne] using all x (𝒭 hx)
  · have bad := jp 0 zA (by rw [eqt,add_zero]) t tA
    simp [w,E,tne] at bad
lemma nl {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) {a b c d : Zm N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (heq : a - b = c - d)
    (h2 : 2 * (a - b) ≠ 0) : a = c /\ b = d := by
  have bk : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    exfalso
    by_cases had : a = d
    · subst had
      exact h2 (by linear_combination heq)
    · rcases bg hv hc hc ha hd had (by linear_combination -bk) with
        ⟨h1, _⟩ | ⟨_, h1⟩
      · exact h2 (by rw [← h1, sub_self, mul_zero])
      · exact h2 (by rw [← h1, sub_self, mul_zero])
  · rcases bg hv ha hd hc hb hcb bk with ⟨h1, h2'⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2'.symm⟩
    · exact absurd (by rw [h1, sub_self, mul_zero]) h2
lemma dl {N : ℕ} (hN : 0 < N) {x y : Zm N} (hx : 2 * x = 0)
    (hy : 2 * y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  haveI : NeZero N := ⟨by omega⟩
  have key : ∀ z : Zm N, 2 * z = 0 -> z ≠ 0 -> 2 * z.val = N := by
    intro z hz hz0
    have h1 : ((2 * z.val : ℕ) : Zm N) = 0 := by
      push_cast
      rw [𝓘]
      exact hz
    obtain ⟨j, hj⟩ := (𝓦 _ _).mp h1
    have hlt := 𝔋 z
    have we : 0 < z.val := 𝔮 (fun h => hz0 ((𝕠 z).mp h))
    rcases j with _ | _ | j
    · omega
    · omega
    · nlinarith
  apply 𝓠
  have := key x hx hx0
  have := key y hy hy0
  omega
lemma fb {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) {d : Zm N}
    (hd : 2 * d ≠ 0) : #(A.filter fun b => b + d ∈ A) ≤ 1 := by
  classical
  apply 𝓴.mpr
  intro b1 h1 b2 h2
  rw [𝒝] at h1 h2
  have := nl hv h1.2 h1.1 h2.2 h2.1 (by ring) (by rw [add_sub_cancel_left]; exact hd)
  exact this.2
lemma jo {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) {d : Zm N}
    (hd : d ≠ 0) : #(A.filter fun b => b + d ∈ A) ≤ 2 := by
  classical
  rcases (A.filter fun b => b + d ∈ A).eq_empty_or_nonempty with h | ⟨b1, hb1⟩
  · rw [h]; simp
  · have sub : (A.filter fun b => b + d ∈ A) ⊆ {b1, b1 + d} := by
      intro b2 hb2
      rw [𝒦, 𝒥]
      by_contra hne
      push_neg at hne
      have m1 := 𝒝.mp hb1
      have m2 := 𝒝.mp hb2
      rcases bg hv m1.1 m2.2 m1.2 m2.1 (Ne.symm hne.2) (by ring) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hd (by linear_combination -h1)
      · exact hne.1 h1.symm
    calc #(A.filter fun b => b + d ∈ A) ≤ #({b1, b1 + d} : Fs (Zm N)) := 𝒱 sub
      _ ≤ 2 := 𝓳
lemma kw {N : ℕ} {A : Fs (Zm N)} {d : Zm N} (hd : d ≠ 0)
    (h2d : 2 * d = 0) (inj : 𝒼 (fun x => 2 * x) (A : Set (Zm N))) :
    #(A.filter fun b => b + d ∈ A) = 0 := by
  classical
  rw [𝓰, 𝖁]
  intro b hb hbd
  have := inj (𝒿.mpr hb) (𝒿.mpr hbd)
    (show 2 * b = 2 * (b + d) by linear_combination -h2d)
  exact hd (by linear_combination -this)
lemma ic {N : ℕ} (A : Fs (Zm N)) (a a' : Zm N) :
    #(A.image (fun b => b + 2 * a) ∩ A.image (fun b => b + 2 * a')) ≤
      #(A.filter fun b => b + (2 * a - 2 * a') ∈ A) := by
  classical
  apply 𝖊 (fun g => g - 2 * a)
  · intro g hg
    rw [𝒿, 𝓅] at hg
    obtain ⟨b, hb, rfl⟩ := 𝒡.mp hg.1
    obtain ⟨b', hb', hbb⟩ := 𝒡.mp hg.2
    rw [𝒿, 𝒝]
    refine ⟨by simpa using hb, ?_⟩
    have : b + 2 * a - 2 * a + (2 * a - 2 * a') = b' := by linear_combination -hbb
    rw [this]; exact hb'
  · intro x _ y _ h
    simpa using h
lemma mb {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (inj : 𝒼 (fun x => 2 * x) (A : Set (Zm N))) :
    #A * (#A + 1) ≤ 2 * #(A.biUnion fun a => A.image (fun b => b + 2 * a)) := by
  classical
  have hb := dj A (fun a => A.image (fun b => b + 2 * a))
  have hF : ∀ a ∈ A, #(A.image (fun b => b + 2 * a)) = #A := fun a _ => 𝒩 _ (add_left_injective _)
  rw [𝒸 rfl hF, 𝒵, smul_eq_mul] at hb
  have ml : ∀ p ∈ A.offDiag,
      #(A.image (fun b => b + 2 * p.1) ∩ A.image (fun b => b + 2 * p.2)) ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := 𝒨.mp hp
    refine (ic A p.1 p.2).trans ?_
    have hd : 2 * p.1 - 2 * p.2 ≠ 0 := by
      intro h
      exact h12 (inj (𝒿.mpr h1) (𝒿.mpr h2)
        (show 2 * p.1 = 2 * p.2 by linear_combination h))
    by_cases h2d : 2 * (2 * p.1 - 2 * p.2) = 0
    · rw [kw hd h2d inj]; omega
    · exact fb hv h2d
  have bk := 𝓐 ml
  rw [𝒵, smul_eq_mul, mul_one] at bk
  have hoff : #A.offDiag + #A = #A * #A := by
    rw [𝓏]; exact 𝕜 (𝕥 _)
  have e : #A * (#A + 1) = #A * #A + #A := by ring
  rw [e]
  generalize #A * #A = s at *
  omega
lemma jm {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A)
    (h : ¬ 𝒼 (fun x => 2 * x) (A : Set (Zm N))) :
    ∃ c' ∈ A, 𝒼 (fun x => 2 * x) ((A.erase c' : Fs (Zm N)) : Set (Zm N)) := by
  classical
  simp only [𝒼, not_forall, exists_prop, 𝒿] at h
  obtain ⟨c, hc, c', hc', hcc, hne⟩ := h
  have hcc' : 2 * (c - c') = 0 := by linear_combination hcc
  have hcc0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨c', hc', ?_⟩
  intro a ha b hb hab
  rw [𝒿, 𝒜] at ha hb
  by_contra hab'
  have ci : 2 * (a - b) = 0 := by
    have hab'' : 2 * a = 2 * b := hab
    linear_combination hab''
  have heq := dl hN ci hcc' (sub_ne_zero.mpr hab') hcc0
  by_cases hbc : b = c
  · subst hbc
    exact ha.1 (by linear_combination heq + hcc')
  · rcases bg hv ha.2 hc' hb.2 hc hbc (by linear_combination heq) with
      ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hab' h1
    · exact hb.1 h1.symm
lemma qn {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A) :
    #A * (#A + 1) ≤ 2 * #(A.biUnion fun a => A.image (fun b => b + 2 * a)) + 4 := by
  classical
  by_cases inj : 𝒼 (fun x => 2 * x) (A : Set (Zm N))
  · have := mb hv inj; omega
  obtain ⟨c', hc', inj0⟩ := jm hN hv inj
  set A0 := A.erase c' with hA0def
  have hA0 : #A0 + 1 = #A := 𝔿 hc'
  have hb := dj A0 (fun a => A.image (fun b => b + 2 * a))
  have hF : ∀ a ∈ A0, #(A.image (fun b => b + 2 * a)) = #A := fun a _ => 𝒩 _ (add_left_injective _)
  rw [𝒸 rfl hF, 𝒵, smul_eq_mul] at hb
  have be : (A0.biUnion fun a => A.image (fun b => b + 2 * a)) ⊆
      (A.biUnion fun a => A.image (fun b => b + 2 * a)) := 𝖎 _ (𝒯 _ _)
  have hR := 𝒱 be
  have ml : ∀ p ∈ A0.offDiag,
      #(A.image (fun b => b + 2 * p.1) ∩ A.image (fun b => b + 2 * p.2)) ≤
        1 + (if 2 * (2 * p.1 - 2 * p.2) = 0 then 1 else 0) := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := 𝒨.mp hp
    refine (ic A p.1 p.2).trans ?_
    have hd : 2 * p.1 - 2 * p.2 ≠ 0 := by
      intro h
      exact h12 (inj0 (𝒿.mpr h1) (𝒿.mpr h2)
        (show 2 * p.1 = 2 * p.2 by linear_combination h))
    by_cases h2d : 2 * (2 * p.1 - 2 * p.2) = 0
    · rw [if_pos h2d]; have := jo hv hd; omega
    · rw [if_neg h2d]; have := fb hv h2d; omega
  have bk := 𝓐 ml
  rw [𝒴, 𝒵, smul_eq_mul, mul_one, ← 𝖋] at bk
  have hS : #(A0.offDiag.filter fun p => 2 * (2 * p.1 - 2 * p.2) = 0) ≤ 2 := by
    set S := A0.offDiag.filter fun p => 2 * (2 * p.1 - 2 * p.2) = 0
    rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h]; simp
    · have key : ∀ p ∈ S, 2 * (p.1 - p.2) ≠ 0 /\ 2 * (2 * (p.1 - p.2)) = 0 := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := 𝒝.mp hp
        obtain ⟨h1, h2, h12⟩ := 𝒨.mp hp1
        refine ⟨fun h => h12 (inj0 (𝒿.mpr h1) (𝒿.mpr h2)
          (show 2 * p.1 = 2 * p.2 by linear_combination h)), by linear_combination hp2⟩
      have img : S.image (fun p => p.1 - p.2) ⊆ {q.1 - q.2, -(q.1 - q.2)} := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := 𝒡.mp hx
        obtain ⟨kp1, kp2⟩ := key p hp
        obtain ⟨kq1, kq2⟩ := key q hq
        have e2 : 2 * (p.1 - p.2) = 2 * (q.1 - q.2) := dl hN kp2 kq2 kp1 kq1
        rw [𝒦, 𝒥]
        by_cases hpq : p.1 - p.2 - (q.1 - q.2) = 0
        · left; linear_combination hpq
        · right
          have e3 := dl hN
            (show 2 * (p.1 - p.2 - (q.1 - q.2)) = 0 by linear_combination e2) kq2 hpq kq1
          linear_combination e3 + kq2
      have injS : 𝒼 (fun p : Zm N × Zm N => p.1 - p.2) (S : Set (Zm N × Zm N)) := by
        intro p hp p' hp' h
        have hpS := 𝒿.mp hp
        have hp'S := 𝒿.mp hp'
        obtain ⟨a1, a2, _⟩ := 𝒨.mp (𝒝.mp hpS).1
        obtain ⟨b1, b2, _⟩ := 𝒨.mp (𝒝.mp hp'S).1
        have := nl hv (𝒭 a1) (𝒭 a2)
          (𝒭 b1) (𝒭 b2) h (key p hpS).1
        exact Prod.ext this.1 this.2
      calc #S = #(S.image fun p => p.1 - p.2) := (𝒷 injS).symm
        _ ≤ #({q.1 - q.2, -(q.1 - q.2)} : Fs (Zm N)) := 𝒱 img
        _ ≤ 2 := 𝓳
  have hoff : #A0.offDiag + #A0 = #A0 * #A0 := by
    rw [𝓏]; exact 𝕜 (𝕥 _)
  rw [← hA0] at hb ⊢
  have e1 : #A0 * (#A0 + 1) = #A0 * #A0 + #A0 := by ring
  have e2 : (#A0 + 1) * (#A0 + 1 + 1) = #A0 * #A0 + 3 * #A0 + 2 := by ring
  rw [e1] at hb
  rw [e2]
  generalize #A0 * #A0 = s at *
  omega
lemma qi {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A) :
    #A ≤ #(A.image fun a => 2 * a) + 1 := by
  classical
  by_cases inj : 𝒼 (fun x => 2 * x) (A : Set (Zm N))
  · rw [𝒷 inj]; omega
  obtain ⟨c', hc', inj0⟩ := jm hN hv inj
  have h1 := 𝔿 hc'
  have h2 : #((A.erase c').image fun a => 2 * a) ≤ #(A.image fun a => 2 * a) := 𝒱 (𝔑 (𝒯 _ _))
  rw [𝒷 inj0] at h2
  omega
def Sq {N : ℕ} (A : Fs (Zm N)) (k : ℕ) : Fs (Zm N) :=
  (A.powersetCard k).image (fun S => ∑ x ∈ S, x)
def Rep {N : ℕ} (A : Fs (Zm N)) (k : ℕ) (X : Fs (Zm N)) : Prop :=
  ∀ x ∈ X, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = k /\ P.sum = x
def ry {N : ℕ} (A : Fs (Zm N)) (k : ℕ) (X : Fs (Zm N)) : Prop :=
  ∀ x ∈ X, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = k /\ ¬ P.Nodup /\ P.sum = x
lemma oh {N : ℕ} (A : Fs (Zm N)) (k : ℕ) : Rep A k (Sq A k) := by
  intro x hx
  obtain ⟨S, hS, rfl⟩ := 𝒡.mp hx
  rw [𝒞] at hS
  exact ⟨S.val, fun a ha => hS.1 ha, by rw [𝓜, hS.2], az S⟩
lemma iz {N : ℕ} {A : Fs (Zm N)} {k : ℕ} {X Y : Fs (Zm N)}
    (hX : Rep A k X) (hY : Rep A k Y) : Rep A k (X ∪ Y) := by
  intro x hx
  rcases 𝒻.mp hx with h | h
  · exact hX x h
  · exact hY x h
lemma fm {N : ℕ} {A : Fs (Zm N)} {k : ℕ} {X : Fs (Zm N)}
    (hX : ry A k X) : Rep A k X := by
  intro x hx
  obtain ⟨P, hP, hc, _, hs⟩ := hX x hx
  exact ⟨P, hP, hc, hs⟩
lemma gu {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) {k : ℕ}
    {X : Fs (Zm N)} (hX : ry A k X) : #(Sq A k ∪ X) = (#A).choose k + #X := by
  classical
  have hdis : Disjoint (Sq A k) X := by
    rw [𝒠]
    intro x hx hxX
    obtain ⟨S, hS, rfl⟩ := 𝒡.mp hx
    rw [𝒞] at hS
    obtain ⟨P, hP, hPc, hPn, hPs⟩ := hX _ hxX
    have := af hv P hP S hS.1 (by rw [hPc, hS.2]) hPs
    exact hPn (this ▸ S.nodup)
  rw [𝒰 hdis]
  unfold Sq
  rw [av hv k]
lemma kv {N : ℕ} (A : Fs (Zm N)) :
    ry A 2 (A.image fun a => 2 * a) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := 𝒡.mp hx
  refine ⟨a ::ₘ a ::ₘ 0, ?_, by simp, ?_, by simp [two_mul]⟩
  · intro b hb
    simp only [𝓾, 𝕂, or_false, or_self] at hb
    rw [hb]; exact ha
  · intro hnd
    rw [𝔥] at hnd
    exact hnd.1 (𝔙 _ _)
lemma nc {N : ℕ} (A : Fs (Zm N)) :
    ry A 3 (A.biUnion fun a => A.image fun b => b + 2 * a) := by
  intro x hx
  obtain ⟨a, ha, hx'⟩ := 𝓄.mp hx
  obtain ⟨b, hb, rfl⟩ := 𝒡.mp hx'
  refine ⟨a ::ₘ a ::ₘ b ::ₘ 0, ?_, by simp, ?_, ?_⟩
  · intro c hc
    simp only [𝓾, 𝕂, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  · intro hnd
    rw [𝔥] at hnd
    exact hnd.1 (𝔙 _ _)
  · simp only [𝓵, 𝕴]; ring
lemma nd {N : ℕ} {A : Fs (Zm N)} {k : ℕ} {X : Fs (Zm N)}
    (hX : Rep A k X) {a0 : Zm N} (ha0 : a0 ∈ A) :
    ry A (k + 2) (X.image fun x => x + 2 * a0) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := 𝒡.mp hy
  obtain ⟨P, hP, hPc, hPs⟩ := hX x hx
  refine ⟨a0 ::ₘ a0 ::ₘ P, ?_, by simp [hPc], ?_, ?_⟩
  · intro c hc
    rcases 𝓾.mp hc with rfl | hc
    · exact ha0
    rcases 𝓾.mp hc with rfl | hc
    · exact ha0
    exact hP c hc
  · intro hnd
    rw [𝔥] at hnd
    exact hnd.1 (𝔙 _ _)
  · rw [𝓵, 𝓵, hPs]; ring
lemma ly {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A)
    {k1 k2 : ℕ} (hk : k1 + k2 = #A) {X Y : Fs (Zm N)} (hX : Rep A k1 X)
    (hY : Rep A k2 Y) : #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y := by
    apply 𝒩
    intro a b hab; linear_combination -hab
  have huni : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ 𝔚 (Zm N) := 𝔁 _
      _ = N := 𝔲 N
  have ff : X ∩ Y' ⊆ Sq A k1 := by
    intro x hx
    rcases 𝓅.1 hx with ⟨hxX, hxY'⟩
    rcases 𝒡.1 hxY' with ⟨y, hyY, hyx⟩
    rcases hX x hxX with ⟨P, hP, hPc, hPs⟩
    rcases hY y hyY with ⟨Q, hQ, hQc, hQs⟩
    have hPQ : ∀ a ∈ P + Q, a ∈ A := by
      intro a ha; rw [𝓗] at ha
      rcases ha with ha | ha
      · exact hP a ha
      · exact hQ a ha
    have qe := af hv (P + Q) hPQ A (𝓓 A)
      (by rw [𝓪, hPc, hQc, hk])
      (by rw [𝓭, hPs, hQs]; linear_combination -hyx)
    have pc : P.Nodup := by
      have yc : P ≤ A.val := by rw [← qe]; exact 𝔜 P Q
      exact 𝔢 yc A.nodup
    let U : Fs (Zm N) := ⟨P, pc⟩
    have px : U ∈ A.powersetCard k1 := by
      rw [𝒞]
      exact ⟨fun a ha => hP a ha, hPc⟩
    exact 𝒡.2 ⟨U, px, by rw [← az]; exact hPs⟩
  have os : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #(Sq A k1) := 𝒱 ff
      _ = (#A).choose k1 := av hv k1
  have hcu := 𝓫 X Y'
  omega
lemma oj {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A)
    (hne : A.Nonempty) :
    ∃ X2 X3 X4 X5 : Fs (Zm N), Rep A 2 X2 /\ Rep A 3 X3 /\ Rep A 4 X4 /\ Rep A 5 X5 /\
      #X4 = (#A).choose 4 + #X2 /\ #X5 = (#A).choose 5 + #X3 /\
      (#A).choose 2 + #A ≤ #X2 + 1 /\ 2 * (#A).choose 3 + #A * (#A + 1) ≤ 2 * #X3 + 4 /\
      (𝒼 (fun x => 2 * x) (A : Set (Zm N)) ->
        (#A).choose 2 + #A ≤ #X2 /\ 2 * (#A).choose 3 + #A * (#A + 1) ≤ 2 * #X3) := by
  classical
  obtain ⟨a0, ha0⟩ := hne
  have r2 : Rep A 2 (Sq A 2 ∪ A.image fun a => 2 * a) :=
    iz (oh A 2) (fm (kv A))
  have r3 : Rep A 3 (Sq A 3 ∪ A.biUnion fun a => A.image fun b => b + 2 * a) :=
    iz (oh A 3) (fm (nc A))
  have c2 := gu hv (kv A)
  have c3 := gu hv (nc A)
  have d4 : ry A 4 ((Sq A 2 ∪ A.image fun a => 2 * a).image fun x => x + 2 * a0) :=
    nd r2 ha0
  have d5 : ry A 5
      ((Sq A 3 ∪ A.biUnion fun a => A.image fun b => b + 2 * a).image fun x => x + 2 * a0) :=
    nd r3 ha0
  refine ⟨_, _, _, _, r2, r3, iz (oh A 4) (fm d4),
    iz (oh A 5) (fm d5), ?_, ?_, ?_, ?_, ?_⟩
  · rw [gu hv d4, 𝒩 _ (add_left_injective _)]
  · rw [gu hv d5, 𝒩 _ (add_left_injective _)]
  · have := qi hN hv; omega
  · have := qn hN hv; omega
  · intro inj
    have h1 : #(A.image fun a => 2 * a) = #A := 𝒷 inj
    have h2 := mb hv inj
    constructor <;> omega
lemma go {N : ℕ} (ae : N % 2 = 1) (A : Fs (Zm N)) :
    𝒼 (fun x => 2 * x) (A : Set (Zm N)) :=
  fun _ _ _ _ h => fn ae h
lemma T7_5 {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A) (hA : #A = 5) :
    27 ≤ N /\ (𝒼 (fun x => 2 * x) (A : Set (Zm N)) -> 30 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    oj hN hv (𝒧.mp (by omega))
  have d := ly hN hv (by omega : 2 + 3 = #A) r2 r3
  have e2 : 𝓑 5 2 = 10 := by decide
  have e3 : 𝓑 5 3 = 10 := by decide
  rw [hA, e2] at d b2
  rw [hA, e3] at b3
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega
lemma T7_6 {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A) (hA : #A = 6) :
    58 ≤ N /\ (𝒼 (fun x => 2 * x) (A : Set (Zm N)) -> 62 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    oj hN hv (𝒧.mp (by omega))
  have d := ly hN hv (by omega : 3 + 3 = #A) r3 r3
  have e2 : 𝓑 6 2 = 15 := by decide
  have e3 : 𝓑 6 3 = 20 := by decide
  rw [hA, e3] at d b3
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega
lemma T7_7 {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A) (hA : #A = 7) :
    88 ≤ N /\ (𝒼 (fun x => 2 * x) (A : Set (Zm N)) -> 91 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    oj hN hv (𝒧.mp (by omega))
  have d := ly hN hv (by omega : 3 + 4 = #A) r3 r4
  have e2 : 𝓑 7 2 = 21 := by decide
  have e3 : 𝓑 7 3 = 35 := by decide
  have e4 : 𝓑 7 4 = 35 := by decide
  rw [hA, e3] at d b3
  rw [hA, e2] at b2
  rw [hA, e4] at c4
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega
lemma T7_8 {N : ℕ} (hN : 0 < N) {A : Fs (Zm N)} (hv : IsValidMod A) (hA : #A = 8) :
    180 ≤ N /\ (𝒼 (fun x => 2 * x) (A : Set (Zm N)) -> 184 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    oj hN hv (𝒧.mp (by omega))
  have d := ly hN hv (by omega : 3 + 5 = #A) r3 r5
  have e2 : 𝓑 8 2 = 28 := by decide
  have e3 : 𝓑 8 3 = 56 := by decide
  have e5 : 𝓑 8 5 = 56 := by decide
  rw [hA, e3] at d b3
  rw [hA, e5] at c5
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega
lemma pv {M : ℕ} (hM : 0 < M) (C : Fs (Zm (2 * M))) (p : ℕ)
    (hp : ∀ a ∈ C, a.val % 2 = p)
    (inj : 𝒼 (fun x => 2 * x) (C : Set (Zm (2 * M)))) :
    𝒼 (fun x => 2 * x) ((C.image fun a => ((a.val / 2 : ℕ) : Zm M)) : Set (Zm M)) := by
  classical
  haveI : NeZero (2 * M) := ⟨by omega⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := 𝒡.mp (𝒿.mp hx)
  obtain ⟨b, hb, rfl⟩ := 𝒡.mp (𝒿.mp hy)
  suffices hab : a = b by rw [hab]
  apply inj (𝒿.mpr ha) (𝒿.mpr hb)
  have h1 : ((2 * (a.val / 2) : ℕ) : Zm M) = ((2 * (b.val / 2) : ℕ) : Zm M) := by
    push_cast
    exact hxy
  rw [𝓿] at h1
  have h2 := (𝕁 2 h1).add_right (2 * p)
  have ea : 2 * a.val = 2 * (2 * (a.val / 2)) + 2 * p := by have := hp a ha; omega
  have eb : 2 * b.val = 2 * (2 * (b.val / 2)) + 2 * p := by have := hp b hb; omega
  rw [← ea, ← eb, ← 𝓿] at h2
  push_cast at h2
  rw [𝓘, 𝓘] at h2
  exact h2
lemma ia {M : ℕ} (hM : 0 < M) (A : Fs (Zm (2 * M)))
    (hv : IsValidMod A) (we : 0 < #A)
    (h : #(A.filter fun a => a.val % 2 = 0) ≤ 1 \/ #(A.filter fun a => a.val % 2 = 1) ≤ 1) :
    ∃ B : Fs (Zm M), #B + 1 = #A /\ IsValidMod B /\
      (𝒼 (fun x => 2 * x) (A : Set (Zm (2 * M))) -> 𝒼 (fun x => 2 * x) (B : Set (Zm M))) := by
  classical
  have fs : #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = #A := by
    have := 𝒶 (s := A) (fun a : Zm (2 * M) => a.val % 2 = 0)
    have e : (A.filter fun a => ¬ (a.val % 2 = 0)) = A.filter fun a => a.val % 2 = 1 := by
      ext x
      simp only [𝒝]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [e] at this
    exact this
  obtain ⟨p, hp⟩ : ∃ p, #A ≤ #(A.filter fun a => a.val % 2 = p) + 1 := by
    rcases h with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  obtain ⟨C, hC, hCc⟩ := 𝖂
    (show #A - 1 ≤ #(A.filter fun a => a.val % 2 = p) by omega)
  have hCp : ∀ a ∈ C, a.val % 2 = p := fun a ha => (𝒝.mp (hC ha)).2
  have hCA : C ⊆ A := hC.trans (𝓧 _ _)
  obtain ⟨hc, hvC⟩ := mt hM C p hCp (isValidMod_subset hCA hv)
  refine ⟨_, by omega, hvC, fun inj => pv hM C p hCp (inj.mono ?_)⟩
  intro x hx
  exact 𝒿.mpr (hCA (𝒿.mp hx))
lemma de {M : ℕ} (hM : 0 < M) (A : Fs (Zm (2 * M)))
    (hv : IsValidMod A) (h : ¬ 𝒼 (fun x => 2 * x) (A : Set (Zm (2 * M)))) :
    ∃ A' : Fs (Zm (2 * M)), #A' = #A /\ (0 : Zm (2 * M)) ∈ A' /\
      ((M : ℕ) : Zm (2 * M)) ∈ A' /\ IsValidMod A' := by
  classical
  simp only [𝒼, not_forall, exists_prop, 𝒿] at h
  obtain ⟨a, ha, b, hb, e, hne⟩ := h
  have wa : 2 * (b - a) = 0 := by linear_combination -e
  have half := ((halves M hM (b - a)).mp wa).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  exact ⟨A.image (fun x => x - a), 𝒩 _ sub_left_injective,
    𝒡.mpr ⟨a, ha, sub_self a⟩, 𝒡.mpr ⟨b, hb, half⟩,
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv⟩
lemma fr {M : ℕ} (hM : 0 < M) (A : Fs (Zm (2 * M)))
    (h0 : (0 : Zm (2 * M)) ∈ A) (hM' : ((M : ℕ) : Zm (2 * M)) ∈ A) (hv : IsValidMod A) :
    ∃ B : Fs (Zm M), #B + 1 = #A /\ IsValidMod B := by
  obtain ⟨B, hB, -, -, hvB⟩ := merge_pair M hM A h0 hM' hv
  have we : 0 < #A := 𝒧.mpr ⟨0, h0⟩
  exact ⟨B, by omega, hvB⟩
lemma Q5 {N : ℕ} (hN : 0 < N) (hlt : N < 28) (A : Fs (Zm N)) (hA : #A = 5)
    (hv : IsValidMod A) : False := by
  have h1 := (T7_5 hN hv hA).1
  have ae : N % 2 = 1 := by omega
  have h2 := (T7_5 hN hv hA).2 (go ae A)
  omega
lemma Q6 {N : ℕ} (hN : 0 < N) (hlt : N < 60) (A : Fs (Zm N)) (hA : #A = 6)
    (hv : IsValidMod A) : False := by
  have h1 := (T7_6 hN hv hA).1
  by_cases inj : 𝒼 (fun x => 2 * x) (A : Set (Zm N))
  · have := (T7_6 hN hv hA).2 inj
    omega
  rcases 𝓬 N with hev | ae
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    obtain ⟨A', hA', h0, hM', hv'⟩ := de hM A hv inj
    obtain ⟨B, hB, hvB⟩ := fr hM A' h0 hM' hv'
    have hM29 : M = 29 := by omega
    have := (T7_5 hM hvB (by omega)).2 (go (by omega) B)
    omega
  · exact inj (go ae A)
lemma Q7 (h1 : H1) (h3 : H3) {N : ℕ} (hN : 0 < N) (hlt : N < 124)
    (A : Fs (Zm N)) (hA : #A = 7) (hv : IsValidMod A) : False := by
  rcases 𝓬 N with hev | ae
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    by_cases inj : 𝒼 (fun x => 2 * x) (A : Set (Zm (2 * M)))
    · by_cases bal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) /\
          2 ≤ #(A.filter fun a => a.val % 2 = 1)
      · have hb := (T7_7 hN hv hA).2 inj
        exact h1 (2 * M) (by omega) hlt (by omega) A hA inj bal.1 bal.2 hv
      · obtain ⟨B, hB, hvB, hBinj⟩ := ia hM A hv (by omega) (by omega)
        have := (T7_6 hM hvB (by omega)).2 (hBinj inj)
        omega
    · obtain ⟨A', hA', h0, hM', hv'⟩ := de hM A hv inj
      obtain ⟨B, hB, hvB⟩ := fr hM A' h0 hM' hv'
      have hM60 : M = 60 := by
        by_contra hne
        by_cases hM60 : M < 60
        · exact Q6 hM hM60 B (by omega) hvB
        · have ae' : M % 2 = 1 := by omega
          have := (T7_6 hM hvB (by omega)).2 (go ae' B)
          omega
      subst hM60
      exact h3 A' (by omega) h0 (by simpa using hM') hv'
  · have := yt ae hv hA
    omega
lemma Q8 (h1 : H1) (h2 : H2) (h3 : H3) {N : ℕ} (hN : 0 < N) (hlt : N < 248)
    (A : Fs (Zm N)) (hA : #A = 8) (hv : IsValidMod A) : False := by
  rcases 𝓬 N with hev | ae
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    have abb : ∀ B : Fs (Zm M), #B = 7 -> IsValidMod B -> False :=
      fun B hB hvB => Q7 h1 h3 hM (by omega) B hB hvB
    by_cases inj : 𝒼 (fun x => 2 * x) (A : Set (Zm (2 * M)))
    · by_cases bal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) /\
          2 ≤ #(A.filter fun a => a.val % 2 = 1)
      · have hb := (T7_8 hN hv hA).2 inj
        exact h2 (2 * M) (by omega) hlt (by omega) A hA inj bal.1 bal.2 hv
      · obtain ⟨B, hB, hvB, -⟩ := ia hM A hv (by omega) (by omega)
        exact abb B (by omega) hvB
    · obtain ⟨A', hA', h0, hM', hv'⟩ := de hM A hv inj
      obtain ⟨B, hB, hvB⟩ := fr hM A' h0 hM' hv'
      exact abb B (by omega) hvB
  · have := ys ae hv hA
    omega
end
theorem main : H1 -> H2 -> H3 -> OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.H3 := by
  intro h1 h2 h3 n N h5 h8 hlo hhi A hA _ _ hv
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hn : n = 5 \/ n = 6 \/ n = 7 \/ n = 8 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · change N < 28 at hhi
    exact Q5 hN hhi A hA hv
  · change N < 60 at hhi
    exact Q6 hN hhi A hA hv
  · change N < 124 at hhi
    exact Q7 h1 h3 hN hhi A hA hv
  · change N < 248 at hhi
    exact Q8 h1 h2 h3 hN hhi A hA hv
end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1
namespace OMA.MinModulusEvenH1
open Finset Arxiv.«2607.08366»
open scoped Pointwise
section Core
lemma az {α : Type*} [AddCommMonoid α] (s : Fs α) :
    s.val.sum = ∑ x ∈ s, x := 𝕡 s
lemma cu {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (c : Zm N) : IsValidMod (A.image (fun x => x + c)) := by
  classical
  have fl : 𝓙 (fun x : Zm N => x + c) := fun a b h => by linear_combination h
  intro m dx fe b hb
  rcases 𝒡.1 hb with ⟨a0, ha0, rfl⟩
  rw [𝒩 A fl, 𝓇 (fun x _ y _ h => fl h)] at dx
  rw [𝓇 (fun x _ y _ h => fl h), 𝓇 (fun x _ y _ h => fl h)] at fe
  have mh : ∑ a ∈ A, (m (a + c) : Zm N) * a = ∑ a ∈ A, a := by
    have il : ∑ a ∈ A, (m (a + c) : Zm N) = (#A : Zm N) := by
      rw [← 𝔤, dx]
    have h1 : ∑ a ∈ A, (m (a + c) : Zm N) * (a + c) =
        ∑ a ∈ A, (m (a + c) : Zm N) * a + (#A : Zm N) * c := by
      simp only [mul_add, 𝒴, ← 𝕢, il]
    have h2 : ∑ a ∈ A, (a + c) = ∑ a ∈ A, a + (#A : Zm N) * c := by
      rw [𝒴, 𝒵, nsmul_eq_mul]
    rw [h1, h2] at fe
    linear_combination fe
  exact hv (fun a => m (a + c)) dx mh a0 ha0
lemma af {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (P : Ms (Zm N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Fs (Zm N)) (hQ : Q ⊆ A)
    (dp : P.card = #Q) (bk : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : Zm N -> ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have js : ∑ x ∈ A, P.count x = P.card := by
    rw [← 𝔬 P]
    symm
    apply 𝔒
    · intro x hx; exact hP x (𝓢.1 hx)
    · intro x _ hx; exact 𝓔.2 (fun h => hx (𝓢.2 h))
  have mg : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← 𝓆, 𝔀, 𝔆.2 hQ]
    simp
  have dx : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine 𝒸 rfl fun x _ => ?_
      dsimp only [m]; have := hle x; omega
    rw [𝒴, 𝒴, mg, js, 𝒵, smul_eq_mul, mul_one] at h1
    omega
  have ju : ∑ x ∈ A, (P.count x : Zm N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : Zm N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (𝔾 P).symm
    rw [← h1]
    symm
    apply 𝔒
    · intro x hx; exact hP x (𝓢.1 hx)
    · intro x _ hx
      rw [𝓔.2 (fun h => hx (𝓢.2 h))]
      simp
  have jt : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [𝒸 rfl this, ← 𝓆, 𝔀,
      𝔆.2 hQ]
  have fe : ∑ x ∈ A, (m x : Zm N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : Zm N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x =
        x + (P.count x : Zm N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : Zm N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N)) =
          1 + (P.count x : Zm N) := by
        have il := congrArg (𝓩 (R := Zm N)) hx
        simpa using il
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : Zm N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : Zm N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : Zm N) * x := by
      rw [← 𝒴, ← 𝒴]
      exact 𝒸 rfl h1
    rw [jt, ju, bk] at h2
    linear_combination h2
  have hm1 := hv m dx fe
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [𝔱 Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [𝓔.2 hxQ]
      omega
  · have h1 : P.count x = 0 := 𝓔.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := 𝓔.2 (fun h => hxA (hQ h))
    rw [h1, h2]
lemma bf {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) (k : ℕ) :
    𝒼 (fun S : Fs (Zm N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Fs (Zm N))) := by
  intro S hS T hT bk
  rw [𝒿, 𝒞] at hS hT
  have bo := af hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [𝓜, hS.2, hT.2]) (by simpa using bk)
  exact 𝔦 bo
lemma av {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [𝒷 (bf hv k), 𝔄]
lemma bg {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {a b c d : Zm N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) : (a = c /\ b = d) \/ (a = d /\ b = c) := by
  classical
  let P : Ms (Zm N) := a ::ₘ b ::ₘ 0
  let Q : Fs (Zm N) := {c, d}
  have qc : Q ⊆ A := by
    intro x hx; simp [Q] at hx; rcases hx with rfl | rfl <;> assumption
  have em : #Q = 2 := 𝒲 hcd
  have fg : ∑ x ∈ Q, x = c + d := 𝒪 hcd
  have yb : ∀ x ∈ P, x ∈ A := by
    intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have bo := af hv P yb Q qc (by simp [P, em])
    (by simp [P, fg, heq])
  have haQ : a ∈ Q := by
    have : a ∈ Q.val := bo ▸ (by simp [P])
    exact this
  have hbQ : b ∈ Q := by
    have : b ∈ Q.val := bo ▸ (by simp [P])
    exact this
  have hab : a ≠ b := by
    intro h; subst h
    have jy := congrArg (𝔟 a) bo
    have h2 : P.count a = 2 := by simp [P]
    have h1 : Q.val.count a ≤ 1 := 𝒹.1 Q.nodup a
    omega
  simp [Q] at haQ hbQ
  rcases haQ with rfl | rfl <;> rcases hbQ with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab
lemma ace {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {a b c : Zm N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c /\ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := au ha hc (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := bg hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
lemma fj {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {a b c d : Zm N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c /\ b = d := by
  have bk : a + d = b + c := by linear_combination heq
  by_cases hbc : b = c
  · subst hbc
    have h3 := ace hv au ha hd hb (by linear_combination bk)
    exact absurd h3.1 hab
  · rcases bg hv ha hd hb hc hbc bk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hab
    · exact ⟨h1, h2.symm⟩
lemma ac {α : Type*} [DecidableEq α] {P : Fs α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a /\ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := 𝓉 (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply 𝒤
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [𝒲 hba.symm, hP]
lemma ao {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {z y : Zm N} (hz : z ∈ A) (hy : y ∈ A) {Q : Fs (Zm N)} (hQ : Q ∈ A.powersetCard 3) :
    2 * z + y ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [𝒞] at hQ
  let P : Ms (Zm N) := z ::ₘ z ::ₘ y ::ₘ 0
  have yb : ∀ x ∈ P, x ∈ A := by
    intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have bo := af hv P yb Q hQ.1 (by simp [P, hQ.2])
    (by simp [P]; linear_combination heq)
  have jy := congrArg (𝔟 z) bo
  have h2 : 2 ≤ P.count z := by simp [P]
  have h1 : Q.val.count z ≤ 1 := 𝒹.1 Q.nodup z
  omega
lemma cn {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {z : Zm N} (hz : z ∈ A) {P Q : Fs (Zm N)}
    (hP : P ∈ A.powersetCard 2) (hQ : Q ∈ A.powersetCard 4) :
    2 * z + ∑ x ∈ P, x ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [𝒞] at hP hQ
  let M : Ms (Zm N) := z ::ₘ z ::ₘ P.val
  have qf : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp [M] at hx; rcases hx with rfl | hxP
    · exact hz
    · exact hP.1 hxP
  have bo := af hv M qf Q hQ.1 (by simp [M, hP.2, hQ.2])
    (by simp [M]; linear_combination heq)
  have jy := congrArg (𝔟 z) bo
  have h2 : 2 ≤ M.count z := by simp [M]
  have h1 : Q.val.count z ≤ 1 := 𝒹.1 Q.nodup z
  omega
lemma cr {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {y1 y2 : Zm N} (hy1 : y1 ∈ A) (hy2 : y2 ∈ A) {Q : Fs (Zm N)}
    (hQ : Q ∈ A.powersetCard 4) :
    2 * y1 + 2 * y2 ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [𝒞] at hQ
  let M : Ms (Zm N) := y1 ::ₘ y1 ::ₘ y2 ::ₘ y2 ::ₘ 0
  have qf : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp [M] at hx; rcases hx with rfl | rfl <;> assumption
  have bo := af hv M qf Q hQ.1 (by simp [M, hQ.2])
    (by simp [M]; linear_combination heq)
  have jy := congrArg (𝔟 y1) bo
  have h2 : 2 ≤ M.count y1 := by simp [M]
  have h1 : Q.val.count y1 ≤ 1 := 𝒹.1 Q.nodup y1
  omega
lemma ep {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {z : Zm N} (hz : z ∈ A) {Q : Fs (Zm N)} (hQ : Q ∈ A.powersetCard 4) :
    4 * z ≠ ∑ x ∈ Q, x := by
  have := cr hv hz hz hQ
  intro h; exact this (by linear_combination h)
lemma bu {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    {P1 Q2 Q1 P2 : Fs (Zm N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hQ1 : Q1 ∈ A.powersetCard 2) (hP2 : P2 ∈ A.powersetCard 2)
    (hdj : Disjoint P1 Q2)
    (bk : ∑ x ∈ P1, x + ∑ x ∈ Q2, x = ∑ x ∈ Q1, x + ∑ x ∈ P2, x) :
    Disjoint Q1 P2 /\ P1 ∪ Q2 = Q1 ∪ P2 := by
  classical
  rw [𝒞] at hP1 hQ2 hQ1 hP2
  let U := P1 ∪ Q2
  have pw : U ⊆ A := 𝒽 hP1.1 hQ2.1
  have mv : #U = 4 := by rw [𝒰 hdj, hP1.2, hQ2.2]
  have mu : ∑ x ∈ U, x = ∑ x ∈ P1, x + ∑ x ∈ Q2, x := 𝓡 hdj
  let M : Ms (Zm N) := Q1.val + P2.val
  have qf : ∀ x ∈ M, x ∈ A := by
    intro x hx; rw [𝓗] at hx
    rcases hx with hx | hx
    · exact hQ1.1 hx
    · exact hP2.1 hx
  have bo := af hv M qf U pw
    (by simp [M, hQ1.2, hP2.2, mv])
    (by simp [M, mu, bk])
  have hnd : M.Nodup := bo ▸ U.nodup
  have zv : Disjoint Q1 P2 := by
    rw [𝒠]
    intro x hx1 hx2
    have jy := 𝒹.1 hnd x
    have h1 : 1 ≤ Q1.val.count x := 𝕈.2 hx1
    have h2 : 1 ≤ P2.val.count x := 𝕈.2 hx2
    have ha : M.count x = Q1.val.count x + P2.val.count x := 𝔩 x Q1.val P2.val
    omega
  refine ⟨zv, ?_⟩
  ext x
  have h1 : x ∈ U ↔ x ∈ U.val := Iff.rfl
  rw [h1, ← bo, 𝓗, 𝒻]
  rfl
lemma self_multiset_repr {N : ℕ} (A : Fs (Zm N)) :
    ∀ x ∈ A, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = 1 /\ P.sum = x := by
  intro x hx
  exact ⟨{x}, fun a ha => by rw [𝕀.1 ha]; exact hx, by simp, by simp⟩
lemma add_multiset_repr {N : ℕ} {A X Y : Fs (Zm N)} {k1 k2 : ℕ}
    (hX : ∀ x ∈ X, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = k1 /\ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Ms (Zm N), (∀ a ∈ Q, a ∈ A) /\ Q.card = k2 /\ Q.sum = y) :
    ∀ z ∈ X + Y, ∃ R : Ms (Zm N), (∀ a ∈ R, a ∈ A) /\ R.card = k1 + k2 /\ R.sum = z := by
  intro z hz
  rcases 𝓃.1 hz with ⟨x, hx, y, hy, rfl⟩
  rcases hX x hx with ⟨P, hP, hPc, hPs⟩
  rcases hY y hy with ⟨Q, hQ, hQc, hQs⟩
  refine ⟨P + Q, ?_, by rw [𝓪, hPc, hQc], by rw [𝓭, hPs, hQs]⟩
  intro a ha
  rw [𝓗] at ha
  rcases ha with ha | ha
  · exact hP a ha
  · exact hQ a ha
lemma complement_inter_le {N : ℕ} (hN : 0 < N) {A X Y : Fs (Zm N)}
    (hv : IsValidMod A) {k1 k2 : ℕ} (hk : k1 + k2 = #A)
    (hX : ∀ x ∈ X, ∃ P : Ms (Zm N), (∀ a ∈ P, a ∈ A) /\ P.card = k1 /\ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Ms (Zm N), (∀ a ∈ Q, a ∈ A) /\ Q.card = k2 /\ Q.sum = y) :
    #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y := 𝒩 Y (fun a b hab => by linear_combination -hab)
  have huni : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ 𝔚 (Zm N) := 𝔁 _
      _ = N := 𝔲 N
  have ff : X ∩ Y' ⊆ (A.powersetCard k1).image (fun U => ∑ u ∈ U, u) := by
    intro x hx
    rcases 𝓅.1 hx with ⟨hxX, hxY'⟩
    rcases 𝒡.1 hxY' with ⟨y, hyY, hyx⟩
    rcases hX x hxX with ⟨P, hP, hPc, hPs⟩
    rcases hY y hyY with ⟨Q, hQ, hQc, hQs⟩
    have hPQ : ∀ a ∈ P + Q, a ∈ A := by
      intro a ha; rw [𝓗] at ha
      rcases ha with ha | ha
      · exact hP a ha
      · exact hQ a ha
    have qe := af hv (P + Q) hPQ A (𝓓 A)
      (by rw [𝓪, hPc, hQc, hk])
      (by rw [𝓭, hPs, hQs]; linear_combination -hyx)
    have pc : P.Nodup := by
      have yc : P ≤ A.val := by rw [← qe]; exact 𝔜 P Q
      exact 𝔢 yc A.nodup
    let U : Fs (Zm N) := ⟨P, pc⟩
    have px : U ∈ A.powersetCard k1 := by
      rw [𝒞]
      exact ⟨fun a ha => hP a ha, hPc⟩
    exact 𝒡.2 ⟨U, px, by rw [← az]; exact hPs⟩
  have os : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #((A.powersetCard k1).image (fun U => ∑ u ∈ U, u)) := 𝒱 ff
      _ = (#A).choose k1 := av hv k1
  have hcu := 𝓫 X Y'
  omega
end Core
section UPairFour
lemma ag {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {d : Zm N} {P1 Q1 P2 Q2 : Fs (Zm N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hdj1 : Disjoint P1 Q1) (zv : Disjoint P2 Q2)
    (hs1 : ∑ x ∈ Q1, x - ∑ x ∈ P1, x = d)
    (hs2 : ∑ x ∈ Q2, x - ∑ x ∈ P2, x = d)
    (hne : (P1, Q1) ≠ (P2, Q2)) :
    P1 ≠ P2 /\ Q1 ≠ Q2 /\ ¬ Disjoint P1 Q2 /\ ¬ Disjoint Q1 P2 /\
    (Disjoint P1 P2 \/ Disjoint Q1 Q2) := by
  classical
  have rr : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    exact hne (Prod.ext rfl (bf hv 2 hQ1 hQ2 hq))
  have aap : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    exact hne (Prod.ext (bf hv 2 hP1 hP2 hp) rfl)
  have aca : ∑ x ∈ P1, x + ∑ x ∈ Q2, x = ∑ x ∈ Q1, x + ∑ x ∈ P2, x := by
    linear_combination hs2 - hs1
  have kp : ¬ Disjoint P1 Q2 := by
    intro hd
    have ⟨_, heq⟩ := bu hv hP1 hQ2 hQ1 hP2 hd aca
    have be : P1 ⊆ P2 := by
      intro x hx
      have hxU : x ∈ Q1 ∪ P2 := heq ▸ 𝓛 Q2 hx
      rcases 𝒻.1 hxU with hxq | hxp
      · exact absurd hxq (𝒠.1 hdj1 hx)
      · exact hxp
    have on := 𝒤 be
      (by rw [(𝒞.1 hP1).2, (𝒞.1 hP2).2])
    exact rr on
  have ko : ¬ Disjoint Q1 P2 := by
    intro hd
    have ⟨_, heq⟩ := bu hv hQ1 hP2 hP1 hQ2 hd aca.symm
    have be : Q1 ⊆ Q2 := by
      intro x hx
      have hxU : x ∈ P1 ∪ Q2 := heq ▸ 𝓛 P2 hx
      rcases 𝒻.1 hxU with hxp | hxq
      · exact absurd hx (𝒠.1 hdj1 hxp)
      · exact hxq
    have hqeq := 𝒤 be
      (by rw [(𝒞.1 hQ1).2, (𝒞.1 hQ2).2])
    exact aap hqeq
  have oq : Disjoint P1 P2 \/ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases 𝒢.1 h.1 with ⟨a, ha1, ha2⟩
    rcases 𝒢.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hba, ef⟩ := ac (𝒞.1 hP1).2 ha1
    obtain ⟨c, hca, ir⟩ := ac (𝒞.1 hP2).2 ha2
    obtain ⟨v, hvu, db⟩ := ac (𝒞.1 hQ1).2 hu1
    obtain ⟨w, hwu, ee⟩ := ac (𝒞.1 hQ2).2 hu2
    have hcv : c = v := by
      rcases 𝒢.1 ko with ⟨x, hxQ1, hxP2⟩
      rw [db] at hxQ1; rw [ir] at hxP2
      simp only [𝒦, 𝒥] at hxQ1 hxP2
      rcases hxQ1 with rfl | rfl
      · exact absurd (by rw [ir]; simpa using hxP2) (𝓊.1 zv hu2)
      · rcases hxP2 with rfl | rfl
        · exact absurd ha1 (𝓊.1 hdj1 (by rw [db]; simp))
        · rfl
    have hbw : b = w := by
      rcases 𝒢.1 kp with ⟨x, hxP1, hxQ2⟩
      rw [ef] at hxP1; rw [ee] at hxQ2
      simp only [𝒦, 𝒥] at hxP1 hxQ2
      rcases hxP1 with rfl | rfl
      · exact absurd (by rw [ee]; simpa using hxQ2) (𝒠.1 zv ha2)
      · rcases hxQ2 with rfl | rfl
        · exact absurd hu1 (𝒠.1 hdj1 (by rw [ef]; simp))
        · rfl
    rw [ef, db, 𝒪 hba.symm, 𝒪 hvu.symm] at hs1
    rw [ir, ee, 𝒪 hca.symm, 𝒪 hwu.symm] at hs2
    subst hcv; subst hbw
    have hbA : b ∈ A := (𝒞.1 hP1).1 (by rw [ef]; simp)
    have hcA : c ∈ A := (𝒞.1 hP2).1 (by rw [ir]; simp)
    have hbc : b = c := au hbA hcA (by linear_combination hs2 - hs1)
    subst hbc
    exact 𝒠.1 hdj1 (show b ∈ P1 by rw [ef]; simp) (by rw [db]; simp)
  exact ⟨rr, aap, kp, ko, oq⟩
lemma cp {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {d : Zm N} (h2d : 2 * d = 0)
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ ∑ x ∈ p.2, x - ∑ x ∈ p.1, x = d) :
    #S ≤ 2 := by
  classical
  by_cases hempty : S = ∅
  · simp [hempty]
  obtain ⟨p0, hp0⟩ := 𝔵.2 hempty
  have be : S ⊆ {p0, (p0.2, p0.1)} := by
    intro p hp
    simp only [𝒦, 𝒥]
    by_contra hneither
    push Not at hneither
    have h0 := hS p0 hp0
    have h1 := hS p hp
    have hci := ag hv au h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2 h1.2.2.2 hneither.1.symm
    have ew : ∑ x ∈ p0.1, x + ∑ x ∈ p.1, x = ∑ x ∈ p0.2, x + ∑ x ∈ p.2, x := by
      linear_combination -h0.2.2.2 - h1.2.2.2 - h2d
    have zl : ¬ Disjoint p0.1 p.1 := by
      intro hd
      have ⟨_, heq⟩ := bu hv h0.1 h1.1 h0.2.1 h1.2.1 hd ew
      have vw : p0.1 ⊆ p.2 := by
        intro x hx
        have hxU : x ∈ p0.2 ∪ p.2 := heq ▸ 𝓛 p.1 hx
        rcases 𝒻.1 hxU with hxq | hxp
        · exact absurd hxq (𝒠.1 h0.2.2.1 hx)
        · exact hxp
      have eg : p0.1 = p.2 := 𝒤 vw
        (by rw [(𝒞.1 h0.1).2, (𝒞.1 h1.2.1).2])
      have vs : ∑ x ∈ p.1, x = ∑ x ∈ p0.2, x := by
        rw [← eg] at ew; linear_combination ew
      have ii : p.1 = p0.2 := bf hv 2 h1.1 h0.2.1 vs
      exact hneither.2 (Prod.ext ii eg.symm)
    have adp : ¬ Disjoint p0.2 p.2 := by
      intro hd
      have ⟨_, heq⟩ := bu hv h0.2.1 h1.2.1 h0.1 h1.1 hd ew.symm
      have vw : p0.2 ⊆ p.1 := by
        intro x hx
        have hxU : x ∈ p0.1 ∪ p.1 := heq ▸ 𝓛 p.2 hx
        rcases 𝒻.1 hxU with hxp | hxq
        · exact absurd hx (𝒠.1 h0.2.2.1 hxp)
        · exact hxq
      have eg : p0.2 = p.1 := 𝒤 vw
        (by rw [(𝒞.1 h0.2.1).2, (𝒞.1 h1.1).2])
      have vs : ∑ x ∈ p.2, x = ∑ x ∈ p0.1, x := by
        rw [← eg] at ew; linear_combination -ew
      have ii : p.2 = p0.1 := bf hv 2 h1.2.1 h0.1 vs
      exact hneither.2 (Prod.ext eg.symm ii)
    rcases hci.2.2.2.2 with hdP | hdQ
    · exact zl hdP
    · exact adp hdQ
  calc #S ≤ #({p0, (p0.2, p0.1)} : Fs _) := 𝒱 be
    _ ≤ 2 := 𝓳
lemma lz {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {d : Zm N}
    (S : Fs (Fs (Zm N) × Fs (Zm N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 /\ p.2 ∈ A.powersetCard 2 /\
      Disjoint p.1 p.2 /\ ∑ x ∈ p.2, x - ∑ x ∈ p.1, x = d) :
    #S ≤ 4 := by
  classical
  by_cases h2d : 2 * d = 0
  · exact le_trans (cp hv au h2d S hS) (by decide)
  by_contra hgt
  have h5 : 5 ≤ #S := by omega
  obtain ⟨p0, hp0⟩ := 𝒧.1 (by omega : 0 < #S)
  have h0 := hS p0 hp0
  obtain ⟨a, ha0⟩ := 𝒧.1 (by rw [(𝒞.1 h0.1).2]; omega)
  obtain ⟨b, hba, hP0eq⟩ := ac (𝒞.1 h0.1).2 ha0
  obtain ⟨u, hu0⟩ := 𝒧.1 (by rw [(𝒞.1 h0.2.1).2]; omega)
  obtain ⟨v, hvu, hQ0eq⟩ := ac (𝒞.1 h0.2.1).2 hu0
  have haA : a ∈ A := (𝒞.1 h0.1).1 ha0
  have hbA : b ∈ A := (𝒞.1 h0.1).1 (by rw [hP0eq]; simp)
  have huA : u ∈ A := (𝒞.1 h0.2.1).1 hu0
  have hvA : v ∈ A := (𝒞.1 h0.2.1).1 (by rw [hQ0eq]; simp)
  have hau : a ≠ u := fun h => 𝒠.1 h0.2.2.1 ha0 (h ▸ hu0)
  have hav : a ≠ v := fun h => 𝒠.1 h0.2.2.1 ha0 (by rw [h, hQ0eq]; simp)
  have hbu : b ≠ u := fun h => 𝒠.1 h0.2.2.1 (by rw [hP0eq]; simp) (h ▸ hu0)
  have hbv : b ≠ v := fun h => 𝒠.1 h0.2.2.1 (show b ∈ p0.1 by rw [hP0eq]; simp) (by rw [h, hQ0eq]; simp)
  let S' := S.erase p0
  have hS'card : 4 ≤ #S' := by rw [𝒣 hp0]; omega
  let SA := S'.filter fun p => ¬ Disjoint p.1 p0.1
  let SB := S'.filter fun p => Disjoint p.1 p0.1 /\ ¬ Disjoint p.2 p0.2
  let SC := S'.filter fun p => Disjoint p.1 p0.1 /\ Disjoint p.2 p0.2
  have hS'part : #SA + #SB + #SC = #S' := by
    have h1 := 𝒶 (s := S') (fun p => ¬ Disjoint p.1 p0.1)
    have h2 := 𝒶
      (s := S'.filter fun p => Disjoint p.1 p0.1) (fun p => ¬ Disjoint p.2 p0.2)
    have e1 : (S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = S'.filter fun p => Disjoint p.1 p0.1 := 𝕎 fun _ _ => not_not
    have e2 : ((S'.filter fun p => Disjoint p.1 p0.1).filter fun p => ¬ Disjoint p.2 p0.2) = SB := by
      ext p; simp [SB, and_assoc]
    have e3 : ((S'.filter fun p => Disjoint p.1 p0.1).filter fun p => ¬ ¬ Disjoint p.2 p0.2) = SC := by
      ext p; simp [SC, and_assoc]
    change #SA + #(S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = #S' at h1
    rw [e1] at h1; rw [e2, e3] at h2; omega
  have ps : ∀ p ∈ S', p.1 ≠ p0.1 /\ p.2 ≠ p0.2 /\ ¬ Disjoint p0.1 p.2 /\ ¬ Disjoint p0.2 p.1 /\
      (Disjoint p0.1 p.1 \/ Disjoint p0.2 p.2) := by
    intro p hp
    have hne : p0 ≠ p := (𝒜.1 hp).1.symm
    have h1 := hS p (𝒜.1 hp).2
    have h := ag hv au h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2 h1.2.2.2 hne
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have ct : ∀ p ∈ SA,
      ∃ ap bp up xp, (ap = a /\ bp = b \/ ap = b /\ bp = a) /\ (up = u \/ up = v) /\
        xp ∉ p0.1 /\ xp ∉ p0.2 /\ p.1 = {ap, up} /\ p.2 = {bp, xp} := by
    intro p hp
    have hpS' := (𝒝.1 hp).1
    have zl : ¬ Disjoint p.1 p0.1 := (𝒝.1 hp).2
    have h1 := hS p (𝒜.1 hpS').2
    have hc := ps p hpS'
    have ev : Disjoint p.2 p0.2 := (hc.2.2.2.2.resolve_left (fun h => zl h.symm)).symm
    rcases 𝒢.1 zl with ⟨ap, hap1, hap0⟩
    rcases 𝒢.1 hc.2.2.2.1 with ⟨up, hup0, jq⟩
    have tu : ap ≠ up := fun h => 𝒠.1 h0.2.2.1 hap0 (h ▸ hup0)
    have hp1eq : p.1 = {ap, up} := by
      symm
      apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 tu, (𝒞.1 h1.1).2]
    rcases 𝒢.1 hc.2.2.1 with ⟨bp, ls, hbp2⟩
    have je : bp ≠ ap := fun h => 𝒠.1 h1.2.2.1 hap1 (h ▸ hbp2)
    obtain ⟨xp, hxp_ne, hp2eq⟩ := ac (𝒞.1 h1.2.1).2 hbp2
    have hxpP0 : xp ∉ p0.1 := by
      rw [hP0eq]; simp only [𝒦, 𝒥]
      rw [hP0eq] at hap0 ls; simp only [𝒦, 𝒥] at hap0 ls
      rintro (rfl | rfl)
      · rcases hap0 with rfl | rfl
        · exact 𝒠.1 h1.2.2.1 hap1 (by rw [hp2eq]; simp)
        · rcases ls with rfl | rfl
          · exact hxp_ne rfl
          · exact je rfl
      · rcases hap0 with rfl | rfl
        · rcases ls with rfl | rfl
          · exact je rfl
          · exact hxp_ne rfl
        · exact 𝒠.1 h1.2.2.1 hap1 (by rw [hp2eq]; simp)
    have hxpQ0 : xp ∉ p0.2 := 𝒠.1 ev (by rw [hp2eq]; simp)
    refine ⟨ap, bp, up, xp, ?_, ?_, hxpP0, hxpQ0, hp1eq, hp2eq⟩
    · rw [hP0eq] at hap0 ls; simp only [𝒦, 𝒥] at hap0 ls
      rcases hap0 with rfl | rfl <;> rcases ls with rfl | rfl
      · exact absurd rfl je
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl je
    · rw [hQ0eq] at hup0; simpa using hup0
  have dq : ∀ q ∈ SB,
      ∃ aq uq vq yq, (aq = a \/ aq = b) /\ (uq = u /\ vq = v \/ uq = v /\ vq = u) /\
        yq ∉ p0.1 /\ yq ∉ p0.2 /\ q.1 = {vq, yq} /\ q.2 = {aq, uq} := by
    intro q hq
    have hqS' := (𝒝.1 hq).1
    have ge : Disjoint q.1 p0.1 := (𝒝.1 hq).2.1
    have adp : ¬ Disjoint q.2 p0.2 := (𝒝.1 hq).2.2
    have h1 := hS q (𝒜.1 hqS').2
    have hc := ps q hqS'
    rcases 𝒢.1 hc.2.2.1 with ⟨aq, haq0, haq2⟩
    rcases 𝒢.1 adp with ⟨uq, dr, huq0⟩
    have tt : aq ≠ uq := fun h => 𝒠.1 h0.2.2.1 haq0 (h ▸ huq0)
    have hq2eq : q.2 = {aq, uq} := by
      symm
      apply 𝒤
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [𝒲 tt, (𝒞.1 h1.2.1).2]
    rcases 𝒢.1 hc.2.2.2.1 with ⟨vq, lr, gp⟩
    have jb : vq ≠ uq := fun h => 𝓊.1 h1.2.2.1 dr (h ▸ gp)
    obtain ⟨yq, hyq_ne, hq1eq⟩ := ac (𝒞.1 h1.1).2 gp
    have hyqQ0 : yq ∉ p0.2 := by
      rw [hQ0eq]; simp only [𝒦, 𝒥]
      rw [hQ0eq] at huq0 lr; simp only [𝒦, 𝒥] at huq0 lr
      rintro (rfl | rfl)
      · rcases huq0 with rfl | rfl
        · exact 𝓊.1 h1.2.2.1 dr (by rw [hq1eq]; simp)
        · rcases lr with rfl | rfl
          · exact hyq_ne rfl
          · exact jb rfl
      · rcases huq0 with rfl | rfl
        · rcases lr with rfl | rfl
          · exact jb rfl
          · exact hyq_ne rfl
        · exact 𝓊.1 h1.2.2.1 dr (by rw [hq1eq]; simp)
    have hyqP0 : yq ∉ p0.1 := 𝒠.1 ge (by rw [hq1eq]; simp)
    refine ⟨aq, uq, vq, yq, ?_, ?_, hyqP0, hyqQ0, hq1eq, hq2eq⟩
    · rw [hP0eq] at haq0; simpa using haq0
    · rw [hQ0eq] at huq0 lr; simp only [𝒦, 𝒥] at huq0 lr
      rcases huq0 with rfl | rfl <;> rcases lr with rfl | rfl
      · exact absurd rfl jb
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl jb
  have ku : ∀ p1 ∈ SA, ∀ p2 ∈ SA, p1 ≠ p2 -> (a ∈ p1.1 /\ b ∈ p2.1) \/ (b ∈ p1.1 /\ a ∈ p2.1) := by
    intro p1 hp1 p2 hp2 hne
    obtain ⟨a1, b1, u1, x1, hab1, _, _, _, hp11, hp12⟩ := ct p1 hp1
    obtain ⟨a2, b2, u2, x2, ci, _, _, _, hp21, hp22⟩ := ct p2 hp2
    have h1 := hS p1 (𝒜.1 (𝒝.1 hp1).1).2
    have h2 := hS p2 (𝒜.1 (𝒝.1 hp2).1).2
    have hci := ag hv au h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 hne
    rcases hab1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases ci with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · rw [ha1] at hp11; rw [hb1] at hp12; rw [ha2] at hp21; rw [hb2] at hp22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact 𝒠.1 hd (show a ∈ p1.1 by rw [hp11]; simp) (by rw [hp21]; simp)
      · exact 𝒠.1 hd (show b ∈ p1.2 by rw [hp12]; simp) (by rw [hp22]; simp)
    · rw [ha1] at hp11; rw [ha2] at hp21
      exact Or.inl ⟨by rw [hp11]; simp, by rw [hp21]; simp⟩
    · rw [ha1] at hp11; rw [ha2] at hp21
      exact Or.inr ⟨by rw [hp11]; simp, by rw [hp21]; simp⟩
    · rw [ha1] at hp11; rw [hb1] at hp12; rw [ha2] at hp21; rw [hb2] at hp22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact 𝒠.1 hd (show b ∈ p1.1 by rw [hp11]; simp) (by rw [hp21]; simp)
      · exact 𝒠.1 hd (show a ∈ p1.2 by rw [hp12]; simp) (by rw [hp22]; simp)
  have aag : #SA ≤ 2 := by
    by_contra h
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := 𝒺.1 (by omega : 1 < #SA)
    obtain ⟨p3, hp3⟩ := 𝒧.1 (by
      have : #((SA.erase p1).erase p2) = #SA - 2 := by
        rw [𝒣 (𝒜.2 ⟨h12.symm, hp2⟩), 𝒣 hp1]; omega
      omega : 0 < #((SA.erase p1).erase p2))
    have h32 : p3 ≠ p2 := (𝒜.1 hp3).1
    have h31 : p3 ≠ p1 := (𝒜.1 (𝒜.1 hp3).2).1
    have jx : p3 ∈ SA := (𝒜.1 (𝒜.1 hp3).2).2
    have h12' := ku p1 hp1 p2 hp2 h12
    have h13' := ku p1 hp1 p3 jx h31.symm
    have h23' := ku p2 hp2 p3 jx h32.symm
    obtain ⟨a1, b1, _, _, hab1, _, _, _, hp11, _⟩ := ct p1 hp1
    obtain ⟨a2, b2, _, _, ci, _, _, _, hp21, _⟩ := ct p2 hp2
    obtain ⟨a3, b3, _, _, hab3, _, _, _, hp31, _⟩ := ct p3 jx
    have lc : ∀ p ∈ SA, ¬ (a ∈ p.1 /\ b ∈ p.1) := by
      intro p hp ⟨ha, hb⟩
      obtain ⟨ap, bp, up, _, habp, hup, _, _, hp1', _⟩ := ct p hp
      rw [hp1'] at ha hb; simp only [𝒦, 𝒥] at ha hb
      rcases habp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hup with rfl | rfl
      · rcases hb with h | h; exact hba h; exact hbu h
      · rcases hb with h | h; exact hba h; exact hbv h
      · rcases ha with h | h; exact hba h.symm; exact hau h
      · rcases ha with h | h; exact hba h.symm; exact hav h
    rcases h12' with ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩
    · rcases h13' with ⟨_, h3b⟩ | ⟨h1b, _⟩
      · rcases h23' with ⟨h2a, _⟩ | ⟨_, h3a⟩
        · exact lc p2 hp2 ⟨h2a, h2b⟩
        · exact lc p3 jx ⟨h3a, h3b⟩
      · exact lc p1 hp1 ⟨h1a, h1b⟩
    · rcases h13' with ⟨h1a, _⟩ | ⟨_, h3a⟩
      · exact lc p1 hp1 ⟨h1a, h1b⟩
      · rcases h23' with ⟨_, h3b⟩ | ⟨h2b, _⟩
        · exact lc p3 jx ⟨h3a, h3b⟩
        · exact lc p2 hp2 ⟨h2a, h2b⟩
  have kt : ∀ q1 ∈ SB, ∀ q2 ∈ SB, q1 ≠ q2 -> (u ∈ q1.2 /\ v ∈ q2.2) \/ (v ∈ q1.2 /\ u ∈ q2.2) := by
    intro q1 hq1 q2 hq2 hne
    obtain ⟨a1, u1, v1, y1, _, huv1, _, _, hq11, hq12⟩ := dq q1 hq1
    obtain ⟨a2, u2, v2, y2, _, huv2, _, _, hq21, hq22⟩ := dq q2 hq2
    have h1 := hS q1 (𝒜.1 (𝒝.1 hq1).1).2
    have h2 := hS q2 (𝒜.1 (𝒝.1 hq2).1).2
    have hci := ag hv au h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 hne
    rcases huv1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases huv2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · rw [hv1] at hq11; rw [hu1] at hq12; rw [hv2] at hq21; rw [hu2] at hq22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact 𝒠.1 hd (show v ∈ q1.1 by rw [hq11]; simp) (by rw [hq21]; simp)
      · exact 𝒠.1 hd (show u ∈ q1.2 by rw [hq12]; simp) (by rw [hq22]; simp)
    · rw [hu1] at hq12; rw [hu2] at hq22
      exact Or.inl ⟨by rw [hq12]; simp, by rw [hq22]; simp⟩
    · rw [hu1] at hq12; rw [hu2] at hq22
      exact Or.inr ⟨by rw [hq12]; simp, by rw [hq22]; simp⟩
    · rw [hv1] at hq11; rw [hu1] at hq12; rw [hv2] at hq21; rw [hu2] at hq22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact 𝒠.1 hd (show u ∈ q1.1 by rw [hq11]; simp) (by rw [hq21]; simp)
      · exact 𝒠.1 hd (show v ∈ q1.2 by rw [hq12]; simp) (by rw [hq22]; simp)
  have aae : #SB ≤ 2 := by
    by_contra h
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := 𝒺.1 (by omega : 1 < #SB)
    obtain ⟨q3, hq3⟩ := 𝒧.1 (by
      have : #((SB.erase q1).erase q2) = #SB - 2 := by
        rw [𝒣 (𝒜.2 ⟨h12.symm, hq2⟩), 𝒣 hq1]; omega
      omega : 0 < #((SB.erase q1).erase q2))
    have h32 : q3 ≠ q2 := (𝒜.1 hq3).1
    have h31 : q3 ≠ q1 := (𝒜.1 (𝒜.1 hq3).2).1
    have zh : q3 ∈ SB := (𝒜.1 (𝒜.1 hq3).2).2
    have h12' := kt q1 hq1 q2 hq2 h12
    have h13' := kt q1 hq1 q3 zh h31.symm
    have h23' := kt q2 hq2 q3 zh h32.symm
    have lb : ∀ q ∈ SB, ¬ (u ∈ q.2 /\ v ∈ q.2) := by
      intro q hq ⟨hu, hvv⟩
      obtain ⟨aq, uq, _, _, haq, huvq, _, _, _, hq2'⟩ := dq q hq
      rw [hq2'] at hu hvv; simp only [𝒦, 𝒥] at hu hvv
      rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases haq with rfl | rfl
      · rcases hvv with h | h; exact hav h.symm; exact hvu h
      · rcases hvv with h | h; exact hbv h.symm; exact hvu h
      · rcases hu with h | h; exact hau h.symm; exact hvu h.symm
      · rcases hu with h | h; exact hbu h.symm; exact hvu h.symm
    rcases h12' with ⟨h1u, h2v⟩ | ⟨h1v, h2u⟩
    · rcases h13' with ⟨_, h3v⟩ | ⟨h1v, _⟩
      · rcases h23' with ⟨h2u, _⟩ | ⟨_, h3u⟩
        · exact lb q2 hq2 ⟨h2u, h2v⟩
        · exact lb q3 zh ⟨h3u, h3v⟩
      · exact lb q1 hq1 ⟨h1u, h1v⟩
    · rcases h13' with ⟨h1u, _⟩ | ⟨_, h3u⟩
      · exact lb q1 hq1 ⟨h1u, h1v⟩
      · rcases h23' with ⟨_, h3v⟩ | ⟨h2v, _⟩
        · exact lb q3 zh ⟨h3u, h3v⟩
        · exact lb q2 hq2 ⟨h2u, h2v⟩
  have mw : ∀ c1 ∈ SC, ∀ c2 ∈ SC, c1 ≠ c2 ->
      ∃ u1 a1 u2 a2 z1 z2, u1 ∈ p0.2 /\ u2 ∈ p0.2 /\ a1 ∈ p0.1 /\ a2 ∈ p0.1 /\
        z1 ∉ p0.1 /\ z1 ∉ p0.2 /\ z2 ∉ p0.1 /\ z2 ∉ p0.2 /\ z1 ≠ z2 /\
        c1.1 = {u1, z1} /\ c1.2 = {a1, z2} /\ c2.1 = {u2, z2} /\ c2.2 = {a2, z1} := by
    intro c1 hc1 c2 hc2 h12
    have hc1S' := (𝒝.1 hc1).1
    have hc2S' := (𝒝.1 hc2).1
    have hdj1P : Disjoint c1.1 p0.1 := (𝒝.1 hc1).2.1
    have hdj1Q : Disjoint c1.2 p0.2 := (𝒝.1 hc1).2.2
    have hdj2P : Disjoint c2.1 p0.1 := (𝒝.1 hc2).2.1
    have hdj2Q : Disjoint c2.2 p0.2 := (𝒝.1 hc2).2.2
    have h1 := hS c1 (𝒜.1 hc1S').2
    have h2 := hS c2 (𝒜.1 hc2S').2
    have er := ag hv au h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 h12
    rcases 𝒢.1 (ps c1 hc1S').2.2.2.1 with ⟨u1, hu10, hu1c⟩
    rcases 𝒢.1 (ps c1 hc1S').2.2.1 with ⟨a1, ha10, ha1c⟩
    rcases 𝒢.1 (ps c2 hc2S').2.2.2.1 with ⟨u2, hu20, hu2c⟩
    rcases 𝒢.1 (ps c2 hc2S').2.2.1 with ⟨a2, ha20, ha2c⟩
    rcases 𝒢.1 er.2.2.1 with ⟨z1, hz1c1, hz1c2⟩
    rcases 𝒢.1 er.2.2.2.1 with ⟨z2, hz2c1, hz2c2⟩
    have ack : z1 ∉ p0.1 := 𝒠.1 hdj1P hz1c1
    have acj : z1 ∉ p0.2 := 𝒠.1 hdj2Q hz1c2
    have aci : z2 ∉ p0.1 := 𝒠.1 hdj2P hz2c2
    have ach : z2 ∉ p0.2 := 𝒠.1 hdj1Q hz2c1
    have sy : z1 ≠ z2 := fun h => 𝒠.1 h1.2.2.1 hz1c1 (h ▸ hz2c1)
    have mk2 : ∀ {P : Fs (Zm N)} {x y : Zm N}, #P = 2 -> x ∈ P -> y ∈ P -> x ≠ y -> P = {x, y} := by
      intro P x y hP hx hy hxy
      symm; apply 𝒤
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [𝒲 hxy, hP]
    refine ⟨u1, a1, u2, a2, z1, z2, hu10, hu20, ha10, ha20, ack, acj, aci, ach, sy, ?_, ?_, ?_, ?_⟩
    · exact mk2 (𝒞.1 h1.1).2 hu1c hz1c1 (fun h => acj (h ▸ hu10))
    · exact mk2 (𝒞.1 h1.2.1).2 ha1c hz2c1 (fun h => aci (h ▸ ha10))
    · exact mk2 (𝒞.1 h2.1).2 hu2c hz2c2 (fun h => ach (h ▸ hu20))
    · exact mk2 (𝒞.1 h2.2.1).2 ha2c hz1c2 (fun h => ack (h ▸ ha20))
  have hSC_le2 : #SC ≤ 2 := by
    by_contra h
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := 𝒺.1 (by omega : 1 < #SC)
    obtain ⟨c3, hc3⟩ := 𝒧.1 (by
      have : #((SC.erase c1).erase c2) = #SC - 2 := by
        rw [𝒣 (𝒜.2 ⟨h12.symm, hc2⟩), 𝒣 hc1]; omega
      omega : 0 < #((SC.erase c1).erase c2))
    have h32 : c3 ≠ c2 := (𝒜.1 hc3).1
    have h31 : c3 ≠ c1 := (𝒜.1 (𝒜.1 hc3).2).1
    have hc3S : c3 ∈ SC := (𝒜.1 (𝒜.1 hc3).2).2
    obtain ⟨u1, a1, u2, a2, z1, z2, hu1, hu2, ha1, ha2, ack, acj, aci, ach, sy,
      hc11, hc12, hc21, hc22⟩ := mw c1 hc1 c2 hc2 h12
    have h1 := hS c1 (𝒜.1 (𝒝.1 hc1).1).2
    have h2 := hS c2 (𝒜.1 (𝒝.1 hc2).1).2
    have h3 := hS c3 (𝒜.1 (𝒝.1 hc3S).1).2
    have hdj3P : Disjoint c3.1 p0.1 := (𝒝.1 hc3S).2.1
    have abp : Disjoint c3.2 p0.2 := (𝒝.1 hc3S).2.2
    have ln := ag hv au h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
      h1.2.2.2 h3.2.2.2 h31.symm
    have ik := ag hv au h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
      h2.2.2.2 h3.2.2.2 h32.symm
    have hz1_c32 : z1 ∈ c3.2 := by
      rcases 𝒢.1 ln.2.2.1 with ⟨x, hx1, hx3⟩
      rw [hc11] at hx1; simp at hx1
      rcases hx1 with rfl | rfl
      · exact absurd hu1 (𝒠.1 abp hx3)
      · exact hx3
    have yv : z2 ∈ c3.2 := by
      rcases 𝒢.1 ik.2.2.1 with ⟨x, hx2, hx3⟩
      rw [hc21] at hx2; simp at hx2
      rcases hx2 with rfl | rfl
      · exact absurd hu2 (𝒠.1 abp hx3)
      · exact hx3
    have yw : z2 ∈ c3.1 := by
      rcases 𝒢.1 ln.2.2.2.1 with ⟨x, hx1, hx3⟩
      rw [hc12] at hx1; simp at hx1
      rcases hx1 with rfl | rfl
      · exact absurd ha1 (𝒠.1 hdj3P hx3)
      · exact hx3
    exact 𝒠.1 h3.2.2.1 yw yv
  have ue : 2 ≤ #SC -> #SA = 0 := by
    intro hsc2
    by_contra hne0
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := 𝒺.1 (by omega : 1 < #SC)
    obtain ⟨p, hp⟩ := 𝒧.1 (by omega : 0 < #SA)
    obtain ⟨u1, a1, u2, a2, z1, z2, hu1, hu2, _, _, _, _, _, _, sy,
      hc11, _, hc21, _⟩ := mw c1 hc1 c2 hc2 h12
    obtain ⟨ap, bp, up, xp, habp, _, _, hxpQ, _, hp2eq⟩ := ct p hp
    have ls : bp ∈ p0.1 := by
      rw [hP0eq]; rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := hS c1 (𝒜.1 (𝒝.1 hc1).1).2
    have h2 := hS c2 (𝒜.1 (𝒝.1 hc2).1).2
    have hpS := hS p (𝒜.1 (𝒝.1 hp).1).2
    have eu' : c1 ≠ p := by
      intro h; subst h; exact (𝒝.1 hp).2 (𝒝.1 hc1).2.1
    have dc' : c2 ≠ p := by
      intro h; subst h; exact (𝒝.1 hp).2 (𝒝.1 hc2).2.1
    have lm := ag hv au h1.1 h1.2.1 hpS.1 hpS.2.1 h1.2.2.1 hpS.2.2.1
      h1.2.2.2 hpS.2.2.2 eu'
    have hci2p := ag hv au h2.1 h2.2.1 hpS.1 hpS.2.1 h2.2.2.1 hpS.2.2.1
      h2.2.2.2 hpS.2.2.2 dc'
    have hxz1 : xp = z1 := by
      rcases 𝒢.1 lm.2.2.1 with ⟨x, hx1, hxp⟩
      rw [hc11] at hx1; rw [hp2eq] at hxp; simp at hx1 hxp
      rcases hx1 with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd hu1 (𝒠.1 h0.2.2.1 ls)
        · exact absurd hu1 hxpQ
      · rcases hxp with rfl | rfl
        · exact absurd ls (𝒠.1 (𝒝.1 hc1).2.1 (by rw [hc11]; simp))
        · exact rfl
    have hxz2 : xp = z2 := by
      rcases 𝒢.1 hci2p.2.2.1 with ⟨x, hx2, hxp⟩
      rw [hc21] at hx2; rw [hp2eq] at hxp; simp at hx2 hxp
      rcases hx2 with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd hu2 (𝒠.1 h0.2.2.1 ls)
        · exact absurd hu2 hxpQ
      · rcases hxp with rfl | rfl
        · exact absurd ls (𝒠.1 (𝒝.1 hc2).2.1 (by rw [hc21]; simp))
        · exact rfl
    exact sy (hxz1.symm.trans hxz2)
  have ud : 2 ≤ #SC -> #SB = 0 := by
    intro hsc2
    by_contra hne0
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := 𝒺.1 (by omega : 1 < #SC)
    obtain ⟨q, hq⟩ := 𝒧.1 (by omega : 0 < #SB)
    obtain ⟨_, a1, _, a2, z1, z2, _, _, ha1, ha2, _, _, _, _, sy,
      _, hc12, _, hc22⟩ := mw c1 hc1 c2 hc2 h12
    obtain ⟨_, _, vq, yq, _, huvq, hyqP, _, hq1eq, _⟩ := dq q hq
    have lr : vq ∈ p0.2 := by
      rw [hQ0eq]; rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := hS c1 (𝒜.1 (𝒝.1 hc1).1).2
    have h2 := hS c2 (𝒜.1 (𝒝.1 hc2).1).2
    have hqS := hS q (𝒜.1 (𝒝.1 hq).1).2
    have eu' : c1 ≠ q := by
      intro h; subst h; exact (𝒝.1 hq).2.2 (𝒝.1 hc1).2.2
    have dc' : c2 ≠ q := by
      intro h; subst h; exact (𝒝.1 hq).2.2 (𝒝.1 hc2).2.2
    have hci1q := ag hv au h1.1 h1.2.1 hqS.1 hqS.2.1 h1.2.2.1 hqS.2.2.1
      h1.2.2.2 hqS.2.2.2 eu'
    have hci2q := ag hv au h2.1 h2.2.1 hqS.1 hqS.2.1 h2.2.2.1 hqS.2.2.1
      h2.2.2.2 hqS.2.2.2 dc'
    have hyz2 : yq = z2 := by
      rcases 𝒢.1 hci1q.2.2.2.1 with ⟨x, hx1, hxq⟩
      rw [hc12] at hx1; rw [hq1eq] at hxq; simp at hx1 hxq
      rcases hx1 with rfl | rfl
      · rcases hxq with rfl | rfl
        · exact absurd lr (𝒠.1 h0.2.2.1 ha1)
        · exact absurd ha1 hyqP
      · rcases hxq with rfl | rfl
        · exact absurd lr (𝒠.1 (𝒝.1 hc1).2.2 (by rw [hc12]; simp))
        · exact rfl
    have hyz1 : yq = z1 := by
      rcases 𝒢.1 hci2q.2.2.2.1 with ⟨x, hx2, hxq⟩
      rw [hc22] at hx2; rw [hq1eq] at hxq; simp at hx2 hxq
      rcases hx2 with rfl | rfl
      · rcases hxq with rfl | rfl
        · exact absurd lr (𝒠.1 h0.2.2.1 ha2)
        · exact absurd ha2 hyqP
      · rcases hxq with rfl | rfl
        · exact absurd lr (𝒠.1 (𝒝.1 hc2).2.2 (by rw [hc22]; simp))
        · exact rfl
    exact sy (hyz1.symm.trans hyz2)
  have hSC_le1 : #SC ≤ 1 := by
    by_contra h
    have hA0 := ue (by omega)
    have hB0 := ud (by omega)
    omega
  have ip : #SA = 2 -> 1 ≤ #SB -> #SB = 1 /\ #SC = 0 := by
    intro hSA2 hSB1
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := 𝒺.1 (by omega : 1 < #SA)
    obtain ⟨pa, hpa, pb, hpb, hab_ne, ha_pa, hb_pb⟩ :
        ∃ pa ∈ SA, ∃ pb ∈ SA, pa ≠ pb /\ a ∈ pa.1 /\ b ∈ pb.1 := by
      rcases ku p1 hp1 p2 hp2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p1, hp1, p2, hp2, h12, h1, h2⟩
      · exact ⟨p2, hp2, p1, hp1, h12.symm, h2, h1⟩
    obtain ⟨aa, ba, u1, x1, haba, hu1, hx1P, hx1Q, hpa1, hpa2⟩ := ct pa hpa
    obtain ⟨ab, bb, u2, x2, habb, hu2, hx2P, hx2Q, hpb1, hpb2⟩ := ct pb hpb
    have h_aa : aa = a /\ ba = b := by
      rcases haba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [hpa1] at ha_pa; simp at ha_pa
        rcases ha_pa with h | h
        · exact absurd h.symm hba
        · rcases hu1 with rfl | rfl
          · exact absurd h hau
          · exact absurd h hav
    have h_ab : ab = b /\ bb = a := by
      rcases habb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpb1] at hb_pb; simp at hb_pb
        rcases hb_pb with h | h
        · exact absurd h hba
        · rcases hu2 with rfl | rfl
          · exact absurd h hbu
          · exact absurd h hbv
      · exact ⟨rfl, rfl⟩
    rw [h_aa.1] at hpa1; rw [h_aa.2] at hpa2
    rw [h_ab.1] at hpb1; rw [h_ab.2] at hpb2
    have el := hS pa (𝒜.1 (𝒝.1 hpa).1).2
    have fc := hS pb (𝒜.1 (𝒝.1 hpb).1).2
    have la : ∀ q ∈ SB, ∃ aq uq vq, q.1 = {vq, x1} /\ q.2 = {aq, uq} /\
        ((aq = a /\ uq = u2 /\ vq = u1) \/ (aq = b /\ uq = u1 /\ vq = u2)) := by
      intro q hq
      obtain ⟨aq, uq, vq, yq, haq, huvq, hyqP, hyqQ, hq1, hq2⟩ := dq q hq
      have hqS := hS q (𝒜.1 (𝒝.1 hq).1).2
      have qw : pa ≠ q := by
        intro h; subst h; exact (𝒝.1 hpa).2 (𝒝.1 hq).2.1
      have qt : pb ≠ q := by
        intro h; subst h; exact (𝒝.1 hpb).2 (𝒝.1 hq).2.1
      have ox := ag hv au el.1 el.2.1 hqS.1 hqS.2.1 el.2.2.1 hqS.2.2.1
        el.2.2.2 hqS.2.2.2 qw
      have ow := ag hv au fc.1 fc.2.1 hqS.1 hqS.2.1 fc.2.2.1 hqS.2.2.1
        fc.2.2.2 hqS.2.2.2 qt
      have yy : yq = x1 := by
        rcases 𝒢.1 ox.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpa2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hbv
            · exact absurd rfl hbu
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
          · exact rfl
      have acl : yq = x2 := by
        rcases 𝒢.1 ow.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpb2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hav
            · exact absurd rfl hau
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
          · exact rfl
      have td : x1 = x2 := yy.symm.trans acl
      have mf : u1 ≠ u2 := by
        have rf := ag hv au el.1 el.2.1 fc.1 fc.2.1 el.2.2.1 fc.2.2.1
          el.2.2.2 fc.2.2.2 hab_ne
        have rb : Disjoint pa.1 pb.1 := rf.2.2.2.2.resolve_right (fun hd =>
          𝒠.1 hd (show x1 ∈ pa.2 by rw [hpa2]; simp) (by rw [hpb2, ← td]; simp))
        intro h; exact 𝒠.1 rb (show u1 ∈ pa.1 by rw [hpa1]; simp) (by rw [hpb1, ← h]; simp)
      refine ⟨aq, uq, vq, by rw [← yy]; exact hq1, hq2, ?_⟩
      rcases haq with rfl | rfl
      · left
        have dr : uq = u2 := by
          rcases 𝒢.1 ow.2.2.1 with ⟨x, hxp, hxq⟩
          rw [hpb1] at hxp; rw [hq2] at hxq; simp at hxp hxq
          rcases hxp with rfl | rfl
          · rcases hxq with rfl | rfl
            · exact absurd rfl hba
            · rcases huvq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hbu
              · exact absurd rfl hbv
          · rcases hxq with rfl | rfl
            · rcases hu2 with rfl | rfl
              · exact absurd rfl hau.symm
              · exact absurd rfl hav.symm
            · exact rfl
        have gp : vq = u1 := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
          rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd rfl mf | exact absurd dr hvu | exact absurd dr hvu.symm
        exact ⟨rfl, dr, gp⟩
      · right
        have et : uq = u1 := by
          rcases 𝒢.1 ox.2.2.1 with ⟨x, hxp, hxq⟩
          rw [hpa1] at hxp; rw [hq2] at hxq; simp at hxp hxq
          rcases hxp with rfl | rfl
          · rcases hxq with rfl | rfl
            · exact absurd rfl hba.symm
            · rcases huvq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hau
              · exact absurd rfl hav
          · rcases hxq with rfl | rfl
            · rcases hu1 with rfl | rfl
              · exact absurd rfl hbu.symm
              · exact absurd rfl hbv.symm
            · exact rfl
        have jj : vq = u2 := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
          rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd rfl mf | exact absurd et hvu | exact absurd et hvu.symm
        exact ⟨rfl, et, jj⟩
    obtain ⟨q0, hq0⟩ := 𝒧.1 (by omega : 0 < #SB)
    obtain ⟨_, _, _, _, _, hq0case⟩ := la q0 hq0
    have td : x1 = x2 := by
      obtain ⟨_, _, _, yq, _, huvq, hyqP, _, hq1, _⟩ := dq q0 hq0
      have hqS := hS q0 (𝒜.1 (𝒝.1 hq0).1).2
      have qw : pa ≠ q0 := fun h => (𝒝.1 hpa).2 (h ▸ (𝒝.1 hq0).2.1)
      have qt : pb ≠ q0 := fun h => (𝒝.1 hpb).2 (h ▸ (𝒝.1 hq0).2.1)
      have ox := ag hv au el.1 el.2.1 hqS.1 hqS.2.1 el.2.2.1 hqS.2.2.1
        el.2.2.2 hqS.2.2.2 qw
      have ow := ag hv au fc.1 fc.2.1 hqS.1 hqS.2.1 fc.2.2.1 hqS.2.2.1
        fc.2.2.2 hqS.2.2.2 qt
      have yy : yq = x1 := by
        rcases 𝒢.1 ox.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpa2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbv; exact absurd rfl hbu
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
          · exact rfl
      have acl : yq = x2 := by
        rcases 𝒢.1 ow.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpb2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hav; exact absurd rfl hau
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
          · exact rfl
      exact yy.symm.trans acl
    subst td
    have mf : u1 ≠ u2 := by
      have rf := ag hv au el.1 el.2.1 fc.1 fc.2.1 el.2.2.1 fc.2.2.1
        el.2.2.2 fc.2.2.2 hab_ne
      have rb : Disjoint pa.1 pb.1 := rf.2.2.2.2.resolve_right (fun hd =>
        𝒠.1 hd (show x1 ∈ pa.2 by rw [hpa2]; simp) (by rw [hpb2]; simp))
      intro h; exact 𝒠.1 rb (show u1 ∈ pa.1 by rw [hpa1]; simp) (by rw [hpb1, ← h]; simp)
    have aaf : #SB = 1 := by
      by_contra eu
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := 𝒺.1 (by omega : 1 < #SB)
      obtain ⟨a1, uq1, vq1, hq11, hq12', hcase1⟩ := la q1 hq1
      obtain ⟨a2, uq2, vq2, hq21, hq22', hcase2⟩ := la q2 hq2
      have hq1S := hS q1 (𝒜.1 (𝒝.1 hq1).1).2
      have hq2S := hS q2 (𝒜.1 (𝒝.1 hq2).1).2
      rcases hcase1 with ⟨ha1, et, gp⟩ | ⟨ha1, et, gp⟩ <;>
      rcases hcase2 with ⟨ha2, dr, jj⟩ | ⟨ha2, dr, jj⟩
      · rw [gp] at hq11; rw [ha1, et] at hq12'; rw [jj] at hq21; rw [ha2, dr] at hq22'
        exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
      · rw [gp] at hq11; rw [ha1, et] at hq12'; rw [jj] at hq21; rw [ha2, dr] at hq22'
        have kj := el.2.2.2
        have ki := fc.2.2.2
        have kh := hq1S.2.2.2
        have kg := hq2S.2.2.2
        have xn : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have xi : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hau2 : a ≠ u2 := by rcases hu2 with rfl | rfl; exact hau; exact hav
        have hbu1 : b ≠ u1 := by rcases hu1 with rfl | rfl; exact hbu; exact hbv
        have xh : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have xm : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have nq : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu1 with rfl | rfl <;> simp)
        have np : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu2 with rfl | rfl <;> simp)
        rw [hpa1, hpa2, 𝒪 xn, 𝒪 xh] at kj
        rw [hpb1, hpb2, 𝒪 xi, 𝒪 xm] at ki
        rw [hq11, hq12', 𝒪 nq, 𝒪 hau2] at kh
        rw [hq21, hq22', 𝒪 np, 𝒪 hbu1] at kg
        have h4x : 4 * x1 = ∑ x ∈ p0.1 ∪ p0.2, x := by
          have hQ0' : p0.2 = {u1, u2} := by
            rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact absurd rfl mf
            · rfl
            · rw [𝔖]
            · exact absurd rfl mf
          rw [𝓡 h0.2.2.1, hP0eq, hQ0', 𝒪 hba.symm, 𝒪 mf]
          linear_combination kj + ki - kh - kg
        have tc : x1 ∈ A := (𝒞.1 el.2.1).1 (by rw [hpa2]; simp)
        have hU4 : p0.1 ∪ p0.2 ∈ A.powersetCard 4 := by
          rw [𝒞]
          exact ⟨𝒽 (𝒞.1 h0.1).1 (𝒞.1 h0.2.1).1,
            by rw [𝒰 h0.2.2.1, (𝒞.1 h0.1).2,
              (𝒞.1 h0.2.1).2]⟩
        exact ep hv tc hU4 h4x
      · rw [gp] at hq11; rw [ha1, et] at hq12'; rw [jj] at hq21; rw [ha2, dr] at hq22'
        have kj := el.2.2.2
        have ki := fc.2.2.2
        have kh := hq1S.2.2.2
        have kg := hq2S.2.2.2
        have xn : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have xi : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hau2 : a ≠ u2 := by rcases hu2 with rfl | rfl; exact hau; exact hav
        have hbu1 : b ≠ u1 := by rcases hu1 with rfl | rfl; exact hbu; exact hbv
        have xh : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have xm : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have nq : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu1 with rfl | rfl <;> simp)
        have np : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu2 with rfl | rfl <;> simp)
        rw [hpa1, hpa2, 𝒪 xn, 𝒪 xh] at kj
        rw [hpb1, hpb2, 𝒪 xi, 𝒪 xm] at ki
        rw [hq11, hq12', 𝒪 np, 𝒪 hbu1] at kh
        rw [hq21, hq22', 𝒪 nq, 𝒪 hau2] at kg
        have h4x : 4 * x1 = ∑ x ∈ p0.1 ∪ p0.2, x := by
          have hQ0' : p0.2 = {u1, u2} := by
            rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact absurd rfl mf
            · rfl
            · rw [𝔖]
            · exact absurd rfl mf
          rw [𝓡 h0.2.2.1, hP0eq, hQ0', 𝒪 hba.symm, 𝒪 mf]
          linear_combination kj + ki - kh - kg
        have tc : x1 ∈ A := (𝒞.1 el.2.1).1 (by rw [hpa2]; simp)
        have hU4 : p0.1 ∪ p0.2 ∈ A.powersetCard 4 := by
          rw [𝒞]
          exact ⟨𝒽 (𝒞.1 h0.1).1 (𝒞.1 h0.2.1).1,
            by rw [𝒰 h0.2.2.1, (𝒞.1 h0.1).2,
              (𝒞.1 h0.2.1).2]⟩
        exact ep hv tc hU4 h4x
      · rw [gp] at hq11; rw [ha1, et] at hq12'; rw [jj] at hq21; rw [ha2, dr] at hq22'
        exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
    have oz : #SC = 0 := by
      by_contra hne0
      obtain ⟨c, hc⟩ := 𝒧.1 (by omega : 0 < #SC)
      have hcS' := (𝒝.1 hc).1
      have ge : Disjoint c.1 p0.1 := (𝒝.1 hc).2.1
      have ev : Disjoint c.2 p0.2 := (𝒝.1 hc).2.2
      have hcS := hS c (𝒜.1 hcS').2
      have ado : pa ≠ c := fun h => (𝒝.1 hpa).2 (h ▸ ge)
      have adn : pb ≠ c := fun h => (𝒝.1 hpb).2 (h ▸ ge)
      have xd := ag hv au el.1 el.2.1 hcS.1 hcS.2.1 el.2.2.1 hcS.2.2.1
        el.2.2.2 hcS.2.2.2 ado
      have aeq := ag hv au fc.1 fc.2.1 hcS.1 hcS.2.1 fc.2.2.1 hcS.2.2.1
        fc.2.2.2 hcS.2.2.2 adn
      have ha_c2 : a ∈ c.2 := by
        rcases 𝒢.1 xd.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpa1] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact hxc
        · exact absurd (by rw [hQ0eq]; rcases hu1 with rfl | rfl <;> simp) (𝒠.1 ev hxc)
      have hb_c2 : b ∈ c.2 := by
        rcases 𝒢.1 aeq.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpb1] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact hxc
        · exact absurd (by rw [hQ0eq]; rcases hu2 with rfl | rfl <;> simp) (𝒠.1 ev hxc)
      have nz : c.2 = {a, b} := by
        symm; apply 𝒤
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [𝒲 hba.symm, (𝒞.1 hcS.2.1).2]
      have hx1_c1 : x1 ∈ c.1 := by
        rcases 𝒢.1 xd.2.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpa2] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact absurd (by rw [hP0eq]; simp) (𝒠.1 ge hxc)
        · exact hxc
      have tc : x1 ∈ A := (𝒞.1 el.2.1).1 (by rw [hpa2]; simp)
      rcases 𝒢.1 (ps c hcS').2.2.2.1 with ⟨w, hw0, hwc1⟩
      have hQ0' : p0.2 = {u1, u2} := by
        rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
        · exact absurd rfl mf
        · rfl
        · rw [𝔖]
        · exact absurd rfl mf
      rw [hQ0'] at hw0; simp at hw0
      rcases hw0 with hw1 | hw2
      · rw [hw1] at hwc1
        have nq : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0', ← h]; simp)
        have oa : c.1 = {u1, x1} := by
          symm; apply 𝒤
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [𝒲 nq, (𝒞.1 hcS.1).2]
        have hsc := hcS.2.2.2
        have hsp := el.2.2.2
        have xn : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have xh : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        rw [oa, nz, 𝒪 nq, 𝒪 hba.symm] at hsc
        rw [hpa1, hpa2, 𝒪 xn, 𝒪 xh] at hsp
        have hax : a = x1 := au haA tc (by linear_combination hsc - hsp)
        exact hx1P (hax ▸ ha0)
      · rw [hw2] at hwc1
        have np : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0', ← h]; simp)
        have oa : c.1 = {u2, x1} := by
          symm; apply 𝒤
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [𝒲 np, (𝒞.1 hcS.1).2]
        have hsc := hcS.2.2.2
        have hsp := fc.2.2.2
        have xi : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have xm : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        rw [oa, nz, 𝒪 np, 𝒪 hba.symm] at hsc
        rw [hpb1, hpb2, 𝒪 xi, 𝒪 xm] at hsp
        have hbx : b = x1 := au hbA tc (by linear_combination hsc - hsp)
        exact hx1P (by rw [hP0eq, ← hbx]; simp)
    exact ⟨aaf, oz⟩
  have mx : #SB = 2 -> 1 ≤ #SA -> #SA = 1 /\ #SC = 0 := by
    intro hSB2 hSA1
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := 𝒺.1 (by omega : 1 < #SB)
    obtain ⟨qu, hqu, qv, hqv, huv_ne, hu_qu, hv_qv⟩ :
        ∃ qu ∈ SB, ∃ qv ∈ SB, qu ≠ qv /\ u ∈ qu.2 /\ v ∈ qv.2 := by
      rcases kt q1 hq1 q2 hq2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨q1, hq1, q2, hq2, h12, h1, h2⟩
      · exact ⟨q2, hq2, q1, hq1, h12.symm, h2, h1⟩
    obtain ⟨a1, uu, vu, y1, ha1, huvu, hy1P, hy1Q, hqu1, hqu2⟩ := dq qu hqu
    obtain ⟨a2, uv, vv, y2, ha2, huvv, hy2P, hy2Q, hqv1, hqv2⟩ := dq qv hqv
    have h_uu : uu = u /\ vu = v := by
      rcases huvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [hqu2] at hu_qu; simp at hu_qu
        rcases hu_qu with h | h
        · rcases ha1 with rfl | rfl; exact absurd h.symm hau; exact absurd h.symm hbu
        · exact absurd h.symm hvu
    have h_uv : uv = v /\ vv = u := by
      rcases huvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hqv2] at hv_qv; simp at hv_qv
        rcases hv_qv with h | h
        · rcases ha2 with rfl | rfl; exact absurd h.symm hav; exact absurd h.symm hbv
        · exact absurd h hvu
      · exact ⟨rfl, rfl⟩
    rw [h_uu.2] at hqu1; rw [h_uu.1] at hqu2
    rw [h_uv.2] at hqv1; rw [h_uv.1] at hqv2
    have kk := hS qu (𝒜.1 (𝒝.1 hqu).1).2
    have kz := hS qv (𝒜.1 (𝒝.1 hqv).1).2
    obtain ⟨p0', hp0'⟩ := 𝒧.1 (by omega : 0 < #SA)
    obtain ⟨ap, bp, up, xp, habp, hup, hxpP, hxpQ, hp1, hp2⟩ := ct p0' hp0'
    have hpS := hS p0' (𝒜.1 (𝒝.1 hp0').1).2
    have adl : qu ≠ p0' := fun h => (𝒝.1 hp0').2 (h ▸ (𝒝.1 hqu).2.1)
    have adj : qv ≠ p0' := fun h => (𝒝.1 hp0').2 (h ▸ (𝒝.1 hqv).2.1)
    have aep := ag hv au kk.1 kk.2.1 hpS.1 hpS.2.1 kk.2.2.1 hpS.2.2.1
      kk.2.2.2 hpS.2.2.2 adl
    have aem := ag hv au kz.1 kz.2.1 hpS.1 hpS.2.1 kz.2.2.1 hpS.2.2.1
      kz.2.2.2 hpS.2.2.2 adj
    have hxy1 : xp = y1 := by
      rcases 𝒢.1 aep.2.2.1 with ⟨x, hxq, hxp⟩
      rw [hqu1] at hxq; rw [hp2] at hxp; simp at hxq hxp
      rcases hxq with rfl | rfl
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbv.symm; exact absurd rfl hav.symm
        · exact absurd (by rw [hQ0eq]; simp) hxpQ
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd (by rw [hP0eq]; simp) hy1P
          · exact absurd (by rw [hP0eq]; simp) hy1P
        · exact rfl
    have hxy2 : xp = y2 := by
      rcases 𝒢.1 aem.2.2.1 with ⟨x, hxq, hxp⟩
      rw [hqv1] at hxq; rw [hp2] at hxp; simp at hxq hxp
      rcases hxq with rfl | rfl
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbu.symm; exact absurd rfl hau.symm
        · exact absurd (by rw [hQ0eq]; simp) hxpQ
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd (by rw [hP0eq]; simp) hy2P
          · exact absurd (by rw [hP0eq]; simp) hy2P
        · exact rfl
    have acn : y1 = y2 := hxy1.symm.trans hxy2
    subst acn
    have kr : a1 ≠ a2 := by
      have aeo := ag hv au kk.1 kk.2.1 kz.1 kz.2.1 kk.2.2.1 kz.2.2.1
        kk.2.2.2 kz.2.2.2 huv_ne
      have aed : Disjoint qu.2 qv.2 := aeo.2.2.2.2.resolve_left (fun hd =>
        𝒠.1 hd (show y1 ∈ qu.1 by rw [hqu1]; simp) (by rw [hqv1]; simp))
      intro h; exact 𝒠.1 aed (show a1 ∈ qu.2 by rw [hqu2]; simp) (by rw [hqv2, ← h]; simp)
    have aah : #SA = 1 := by
      by_contra eu
      have hA2 : #SA = 2 := by omega
      exact absurd (ip hA2 (by omega)).1 (by omega)
    have oz : #SC = 0 := by
      by_contra hne0
      obtain ⟨c, hc⟩ := 𝒧.1 (by omega : 0 < #SC)
      have hcS' := (𝒝.1 hc).1
      have ge : Disjoint c.1 p0.1 := (𝒝.1 hc).2.1
      have ev : Disjoint c.2 p0.2 := (𝒝.1 hc).2.2
      have hcS := hS c (𝒜.1 hcS').2
      have adm : qu ≠ c := fun h => (𝒝.1 hqu).2.2 (h ▸ ev)
      have adk : qv ≠ c := fun h => (𝒝.1 hqv).2.2 (h ▸ ev)
      have xc := ag hv au kk.1 kk.2.1 hcS.1 hcS.2.1 kk.2.2.1 hcS.2.2.1
        kk.2.2.2 hcS.2.2.2 adm
      have aen := ag hv au kz.1 kz.2.1 hcS.1 hcS.2.1 kz.2.2.1 hcS.2.2.1
        kz.2.2.2 hcS.2.2.2 adk
      have hu_c1 : u ∈ c.1 := by
        rcases 𝒢.1 xc.2.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqu2] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hP0eq]; rcases ha1 with rfl | rfl <;> simp) (𝒠.1 ge hxc)
        · exact hxc
      have hv_c1 : v ∈ c.1 := by
        rcases 𝒢.1 aen.2.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqv2] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hP0eq]; rcases ha2 with rfl | rfl <;> simp) (𝒠.1 ge hxc)
        · exact hxc
      have oa : c.1 = {u, v} := by
        symm; apply 𝒤
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [𝒲 hvu.symm, (𝒞.1 hcS.1).2]
      have hy1_c2 : y1 ∈ c.2 := by
        rcases 𝒢.1 xc.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqu1] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hQ0eq]; simp) (𝒠.1 ev hxc)
        · exact hxc
      have hy1A : y1 ∈ A := (𝒞.1 kk.1).1 (by rw [hqu1]; simp)
      rcases 𝒢.1 (ps c hcS').2.2.1 with ⟨w, hw0, hwc2⟩
      have hP0' : p0.1 = {a1, a2} := by
        rw [hP0eq]; rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        · exact absurd rfl kr
        · rfl
        · rw [𝔖]
        · exact absurd rfl kr
      rw [hP0'] at hw0; simp at hw0
      rcases hw0 with hw1 | hw2
      · rw [hw1] at hwc2
        have abs : a1 ≠ y1 := fun h => hy1P (by rw [hP0', ← h]; simp)
        have nz : c.2 = {a1, y1} := by
          symm; apply 𝒤
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [𝒲 abs, (𝒞.1 hcS.2.1).2]
        have hsc := hcS.2.2.2
        have hsq := kk.2.2.2
        have hvy1 : v ≠ y1 := fun h => hy1Q (by rw [hQ0eq, ← h]; simp)
        have ha1u : a1 ≠ u := by rcases ha1 with rfl | rfl; exact hau; exact hbu
        rw [oa, nz, 𝒪 hvu.symm, 𝒪 abs] at hsc
        rw [hqu1, hqu2, 𝒪 hvy1, 𝒪 ha1u] at hsq
        have huy : u = y1 := au huA hy1A (by linear_combination hsq - hsc)
        exact hy1Q (huy ▸ hu0)
      · rw [hw2] at hwc2
        have abr : a2 ≠ y1 := fun h => hy1P (by rw [hP0', ← h]; simp)
        have nz : c.2 = {a2, y1} := by
          symm; apply 𝒤
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [𝒲 abr, (𝒞.1 hcS.2.1).2]
        have hsc := hcS.2.2.2
        have hsq := kz.2.2.2
        have huy1 : u ≠ y1 := fun h => hy1Q (by rw [hQ0eq, ← h]; simp)
        have ha2v : a2 ≠ v := by rcases ha2 with rfl | rfl; exact hav; exact hbv
        rw [oa, nz, 𝒪 hvu.symm, 𝒪 abr] at hsc
        rw [hqv1, hqv2, 𝒪 huy1, 𝒪 ha2v] at hsq
        have hvy : v = y1 := au hvA hy1A (by linear_combination hsq - hsc)
        exact hy1Q (by rw [hQ0eq, ← hvy]; simp)
    exact ⟨aah, oz⟩
  by_cases hA2 : #SA = 2
  · have hB1 : 1 ≤ #SB := by omega
    have hkill := ip hA2 hB1
    omega
  · have hB2 : #SB = 2 := by omega
    have hA1 : 1 ≤ #SA := by omega
    have hkill := mx hB2 hA1
    omega
end UPairFour
section Sum3AndSum4
lemma bv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
    congr 1; ext g; simp only [𝒝, 𝓄]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [𝒸 rfl h1, 𝔞]
  refine 𝒸 rfl fun g _ => ?_
  rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
lemma ay {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 /\ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rcases 𝒨.1 hp with ⟨hp1, _, _⟩
    rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
    congr 1; ext g; simp only [𝒝, 𝓅, 𝓄]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨p.1, hp1, h1⟩, h1, h2⟩, fun h => h.2⟩
  rw [𝒸 rfl h1, 𝔞]
  refine 𝒸 rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have h2 : (A.offDiag.filter fun p => g ∈ F p.1 /\ g ∈ F p.2) = B.offDiag := by
    ext p; simp only [𝒝, 𝒨, B]; tauto
  rw [← 𝓆, 𝒵, smul_eq_mul, mul_one, h2, 𝓏]
  cases hc : #B with
  | zero => simp
  | succ k => simp [𝓯]
lemma dj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    2 * ∑ z ∈ A, #(F z) ≤ 2 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [bv, ay, 𝓮]
  have h2U : 2 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 2 := by
    rw [𝒵, smul_eq_mul, mul_comm]
  rw [h2U, ← 𝒴]
  refine 𝓐 fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | _ | m
  · simp
  · simp
  · simp only [𝓽]; nlinarith
lemma fv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fs α) (F : α -> Fs β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [bv, ay, 𝓮]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [𝒵, smul_eq_mul, mul_comm]
  rw [h6U, ← 𝒴]
  refine 𝓐 fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · simp
  · simp only [𝓽]; nlinarith
lemma ds (n : ℕ) : n * n - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simp [𝓯]
lemma card_sum3_bound {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N))) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : Zm N -> Fs (Zm N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image (fun P => ∑ x ∈ P, x)
  have rl : ∀ z ∈ A, #(T z) = #A := fun z _ => 𝒩 A (fun a b hab => by linear_combination hab)
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [𝒸 rfl rl, 𝒵, smul_eq_mul]
  let bh := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let cd := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #bh + #cd = #A * (#A - 1) := by
    have h1 := 𝒶 (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #bh + #cd = #A.offDiag at h1
    rw [𝓏, ds] at h1
    exact h1
  have le : ∀ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤
      if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then 1 else 0 := by
    intro p hp
    rcases 𝒨.1 hp with ⟨hp1, hp2, hne⟩
    split_ifs with hL
    · rw [𝓴]
      intro g1 hg1 g2 hg2
      rcases 𝓅.1 hg1 with ⟨h11, h12⟩
      rcases 𝓅.1 hg2 with ⟨h21, h22⟩
      rcases 𝒡.1 h11 with ⟨a1, ha1, rfl⟩
      rcases 𝒡.1 h12 with ⟨b1, hb1, eg⟩
      rcases 𝒡.1 h21 with ⟨a2, ha2, rfl⟩
      rcases 𝒡.1 h22 with ⟨b2, hb2, ii⟩
      have xj : b1 - a1 = 2 * (p.1 - p.2) := by linear_combination eg
      have hba2 : b2 - a2 = 2 * (p.1 - p.2) := by linear_combination ii
      have mm : b1 ≠ a1 := by
        intro h; subst h
        exact hne (au hp1 hp2 (by linear_combination -xj))
      have hdi := fj hv au hb1 ha1 hb2 ha2 mm (by rw [xj, hba2])
      rw [hdi.2]
    · rw [𝕕, 𝓰, 𝓚]
      intro g hg
      rcases 𝓅.1 hg with ⟨hg1, hg2⟩
      rcases 𝒡.1 hg1 with ⟨a, ha, rfl⟩
      rcases 𝒡.1 hg2 with ⟨b, hb, heq⟩
      exact hL ⟨b, hb, a, ha, by linear_combination -heq⟩
  have lf : ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤ #bh := by
    calc ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2)
        ≤ ∑ p ∈ A.offDiag, (if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then (1 : ℕ) else 0) := 𝓐 le
      _ = #bh := by rw [← 𝓆, 𝒵, smul_eq_mul, mul_one]
  have jz := dj A T
  rw [hS1] at jz
  have hR3_2 : 2 * (#A + (#A).choose 2) + #cd ≤ 2 * #R3 := by
    have kq : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [𝓸, 𝓹]
      exact (𝓲 #A).two_dvd
    have hsq : #A * #A = #A + #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [𝓯]; ring
    change 2 * (#A * #A) ≤ 2 * #R3 + _ at jz
    omega
  have hdj : Disjoint R3 S3 := by
    rw [𝒠]
    intro g hg1 hg2
    rcases 𝓄.1 hg1 with ⟨z, hz, hgT⟩
    rcases 𝒡.1 hgT with ⟨y, hy, rfl⟩
    rcases 𝒡.1 hg2 with ⟨P, hP, iq⟩
    exact ao hv hz hy hP iq.symm
  have be : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases 𝒻.1 hg with hg | hg
    · rcases 𝓄.1 hg with ⟨z, hz, hgT⟩
      rcases 𝒡.1 hgT with ⟨y, hy, rfl⟩
      exact 𝓃.2 ⟨z + z, 𝓃.2 ⟨z, hz, z, hz, rfl⟩, y, hy, by ring⟩
    · rcases 𝒡.1 hg with ⟨P, hP, rfl⟩
      rw [𝒞] at hP
      obtain ⟨u, huP⟩ := 𝒧.1 (by omega : 0 < #P)
      have yd : #(P.erase u) = 2 := by rw [𝒣 huP, hP.2]
      obtain ⟨v, hvPe⟩ := 𝒧.1 (by omega : 0 < #(P.erase u))
      obtain ⟨w, hwv, hPeeq⟩ := ac yd hvPe
      have hvu : v ≠ u := (𝒜.1 hvPe).1
      have hwu : w ≠ u := (𝒜.1 (by rw [hPeeq]; simp)).1
      have bl : P = insert u {v, w} := by rw [← hPeeq, 𝓒 huP]
      have me : u ∉ ({v, w} : Fs (Zm N)) := by simp [hvu.symm, hwu.symm]
      rw [bl, 𝒾 me, 𝒪 hwv.symm]
      exact 𝓃.2 ⟨u + v, 𝓃.2 ⟨u, hP.1 huP, v, hP.1 (𝒜.1 hvPe).2, rfl⟩,
        w, hP.1 (𝒜.1 (by rw [hPeeq]; simp)).2, by ring⟩
  have aaj : #S3 = (#A).choose 3 := av hv 3
  have xf : #R3 + #S3 ≤ #(A + A + A) := by
    rw [← 𝒰 hdj]
    exact 𝒱 be
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #cd ≤ 2 * #(A + A + A)
  omega
lemma cx {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {z1 z2 : Zm N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ 4 := by
  classical
  let d := 2 * (z1 - z2)
  have hd0 : d ≠ 0 := fun h => hne (au hz1 hz2 (by linear_combination h))
  let kd := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let kc := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let iv := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = d
  have pd : ∀ pq ∈ iv, pq.1 ∈ A.powersetCard 2 /\ pq.2 ∈ A.powersetCard 2 /\
      Disjoint pq.1 pq.2 /\ ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = d := by
    intro pq hpq
    rcases 𝒝.1 hpq with ⟨ig, cf⟩
    rcases 𝓋.1 ig with ⟨hP, hQ⟩
    refine ⟨hP, hQ, ?_, cf⟩
    rw [𝒠]
    intro x hxP hxQ
    obtain ⟨p, hpx, bl⟩ := ac (𝒞.1 hP).2 hxP
    obtain ⟨q, hqx, dd⟩ := ac (𝒞.1 hQ).2 hxQ
    rw [bl, dd, 𝒪 hpx.symm, 𝒪 hqx.symm] at cf
    have hpA : p ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
    have hqA : q ∈ A := (𝒞.1 hQ).1 (by rw [dd]; simp)
    exact hU ⟨q, hqA, p, hpA, by linear_combination -cf⟩
  have be : kd ∩ kc ⊆ iv.image (fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := by
    intro g hg
    rcases 𝓅.1 hg with ⟨h1, h2⟩
    rcases 𝒡.1 h1 with ⟨P, hP, rfl⟩
    rcases 𝒡.1 h2 with ⟨Q, hQ, heq⟩
    refine 𝒡.2 ⟨(P, Q), 𝒝.2 ⟨𝓋.2 ⟨hP, hQ⟩, ?_⟩, rfl⟩
    dsimp [d]; linear_combination heq
  calc #(kd ∩ kc) ≤ #(iv.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := 𝒱 be
    _ ≤ #iv := 𝓶
    _ ≤ 4 := lz hv au iv pd
lemma cy {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N)))
    {z1 z2 : Zm N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ #A - 1 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have im : c0 ≠ a0 := fun h => hne (au hz1 hz2 (by rw [h] at hca; linear_combination hca))
  let kd := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let kc := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  let Rem := (kd ∩ kc) \ Sh
  have xw : #Sh ≤ #A - 2 := by
    calc #Sh ≤ #((A.erase c0).erase a0) := 𝓶
      _ = #A - 2 := by
        rw [𝒣 (𝒜.2 ⟨im.symm, ha0⟩), 𝒣 hc0]
        omega
  have ss : #Rem ≤ 1 := by
    rw [𝓴]
    intro g1 hg1 g2 hg2
    have gd : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b /\ g = 2 * z1 + c0 + b := by
      intro g hg
      rcases 𝓍.1 hg with ⟨os, hnotSh⟩
      rcases 𝓅.1 os with ⟨h1, h2⟩
      rcases 𝒡.1 h1 with ⟨P, hP, rfl⟩
      rcases 𝒡.1 h2 with ⟨Q, hQ, heq⟩
      have ek : ∑ x ∈ Q, x - ∑ x ∈ P, x = c0 - a0 := by linear_combination heq + hca
      have abq : Disjoint P Q := by
        rw [𝒠]
        intro x hxP hxQ
        obtain ⟨p, hpx, bl⟩ := ac (𝒞.1 hP).2 hxP
        obtain ⟨q, hqx, dd⟩ := ac (𝒞.1 hQ).2 hxQ
        rw [bl, dd, 𝒪 hpx.symm, 𝒪 hqx.symm] at ek
        have hpA : p ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
        have hqA : q ∈ A := (𝒞.1 hQ).1 (by rw [dd]; simp)
        have hdi := fj hv au hqA hpA hc0 ha0
          (fun h => im (by linear_combination -ek + h)) (by linear_combination ek)
        have vg : x ≠ a0 := hdi.2 ▸ hpx.symm
        have vf : x ≠ c0 := hdi.1 ▸ hqx.symm
        have hxA : x ∈ A := (𝒞.1 hP).1 hxP
        have hx_in : x ∈ (A.erase c0).erase a0 :=
          𝒜.2 ⟨vg, 𝒜.2 ⟨vf, hxA⟩⟩
        apply hnotSh
        refine 𝒡.2 ⟨x, hx_in, ?_⟩
        rw [bl, 𝒪 hpx.symm, hdi.2]; ring
      have zy : c0 ∈ P := by
        by_contra hc0nP
        have hP3 : insert c0 P ∈ A.powersetCard 3 := by
          rw [𝒞]
          exact ⟨𝓌 hc0 (𝒞.1 hP).1,
            by rw [𝒳 hc0nP, (𝒞.1 hP).2]⟩
        by_cases rj : a0 ∈ Q
        · obtain ⟨d, hda, dd⟩ := ac (𝒞.1 hQ).2 rj
          have hdA : d ∈ A := (𝒞.1 hQ).1 (by rw [dd]; simp)
          apply ao hv ha0 hdA hP3
          rw [𝒾 hc0nP]
          rw [dd, 𝒪 hda.symm] at ek
          linear_combination ek
        · have hQ3 : insert a0 Q ∈ A.powersetCard 3 := by
            rw [𝒞]
            exact ⟨𝓌 ha0 (𝒞.1 hQ).1,
              by rw [𝒳 rj, (𝒞.1 hQ).2]⟩
          have h3eq := bf hv 3 hP3 hQ3 (by
            dsimp only; rw [𝒾 hc0nP, 𝒾 rj]; linear_combination -ek)
          obtain ⟨p, hpP⟩ := 𝒧.1 (by rw [(𝒞.1 hP).2]; omega)
          have abf : p ∈ insert a0 Q := h3eq ▸ 𝒬 hpP
          rw [𝒦] at abf
          rcases abf with hpa0 | hpQ
          · obtain ⟨p2, hp2p, bl⟩ := ac (𝒞.1 hP).2 hpP
            have abh : p2 ∈ insert a0 Q := h3eq ▸ 𝒬 (by rw [bl]; simp)
            rw [𝒦] at abh
            rcases abh with h | hp2Q
            · exact hp2p (h.trans hpa0.symm)
            · exact 𝒠.1 abq (by rw [bl]; simp) hp2Q
          · exact 𝒠.1 abq hpP hpQ
      have rj : a0 ∈ Q := by
        by_contra ha0nQ
        have hQ3 : insert a0 Q ∈ A.powersetCard 3 := by
          rw [𝒞]
          exact ⟨𝓌 ha0 (𝒞.1 hQ).1,
            by rw [𝒳 ha0nQ, (𝒞.1 hQ).2]⟩
        obtain ⟨b, hbc, bl⟩ := ac (𝒞.1 hP).2 zy
        have hbA : b ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
        apply ao hv hc0 hbA hQ3
        rw [𝒾 ha0nQ]
        rw [bl, 𝒪 hbc.symm] at ek
        linear_combination -ek
      obtain ⟨b, hbc, bl⟩ := ac (𝒞.1 hP).2 zy
      obtain ⟨d, hda, dd⟩ := ac (𝒞.1 hQ).2 rj
      have hbA : b ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
      have hdA : d ∈ A := (𝒞.1 hQ).1 (by rw [dd]; simp)
      rw [bl, dd, 𝒪 hbc.symm, 𝒪 hda.symm] at ek
      refine ⟨d, hdA, b, hbA, by linear_combination -ek, ?_⟩
      rw [bl, 𝒪 hbc.symm]; ring
    rcases gd g1 hg1 with ⟨d1, hd1, b1, hb1, eg, rfl⟩
    rcases gd g2 hg2 with ⟨d2, hd2, b2, hb2, ii, rfl⟩
    have xa : d1 ≠ b1 := fun h => im (au hc0 ha0 (by rw [h] at eg; linear_combination eg))
    have hdi := fj hv au hd1 hb1 hd2 hb2 xa (by rw [← eg, ← ii])
    rw [hdi.2]
  have hA2 : 2 ≤ #A := by
    rw [← 𝒲 im]
    exact 𝒱 (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hcu : #(kd ∩ kc) ≤ #Sh + #Rem := by
    have be : kd ∩ kc ⊆ Sh ∪ Rem := by
      intro x hx; by_cases h : x ∈ Sh
      · exact 𝓛 _ h
      · exact 𝔝 _ (𝓍.2 ⟨hx, h⟩)
    exact le_trans (𝒱 be) (𝔨 Sh Rem)
  change #(kd ∩ kc) ≤ #A - 1
  omega
lemma card_sum4_bound {N : ℕ} {A : Fs (Zm N)} (hv : IsValidMod A)
    (au : 𝒼 (fun x => 2 * x) (A : Set (Zm N))) (hn5 : 5 ≤ #A) :
    6 * (#A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4) +
      (#A - 5) * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      6 * #(A + A + A + A) + 6 * #A := by
  classical
  let S : Zm N -> Fs (Zm N) := fun z => (A.powersetCard 2).image (fun P => 2 * z + ∑ x ∈ P, x)
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image (fun P => ∑ x ∈ P, x)
  have rm : ∀ z ∈ A, #(S z) = (#A).choose 2 := fun z _ => by
    rw [𝒷]
    · exact 𝔄 2 A
    · intro P hP Q hQ heq; exact bf hv 2 hP hQ (by linear_combination heq)
  have hS1 : 4 * ∑ z ∈ A, #(S z) = 2 * #A * #A * (#A - 1) := by
    rw [𝒸 rfl rm, 𝒵, smul_eq_mul]
    have kq : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [𝓸, 𝓹]
      exact (𝓲 #A).two_dvd
    calc 4 * (#A * (#A).choose 2) = 2 * #A * (2 * (#A).choose 2) := by ring
      _ = 2 * #A * (#A * (#A - 1)) := by rw [kq]
      _ = 2 * #A * #A * (#A - 1) := by ring
  let P_L : Zm N × Zm N -> Prop := fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let bh := A.offDiag.filter P_L
  let cd := A.offDiag.filter (fun p => ¬ P_L p)
  have hLU : #bh + #cd = #A * (#A - 1) := by
    have h1 := 𝒶 (s := A.offDiag) P_L
    change #bh + #cd = #A.offDiag at h1
    rw [𝓏, ds] at h1
    exact h1
  have lf : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤ (#A - 1) * #bh + 4 * #cd := by
    have fs := 𝕶 A.offDiag P_L
      (f := fun p => #(S p.1 ∩ S p.2))
    rw [← fs]
    have hLsum : ∑ p ∈ bh, #(S p.1 ∩ S p.2) ≤ (#A - 1) * #bh := by
      calc ∑ p ∈ bh, #(S p.1 ∩ S p.2)
          ≤ ∑ _p ∈ bh, (#A - 1) := by
            refine 𝓐 fun p hp => ?_
            rcases 𝒝.1 hp with ⟨hpO, hL⟩
            rcases 𝒨.1 hpO with ⟨h1, h2, hne⟩
            exact cy hv au h1 h2 hne hL
        _ = (#A - 1) * #bh := by rw [𝒵, smul_eq_mul, mul_comm]
    have mu : ∑ p ∈ cd, #(S p.1 ∩ S p.2) ≤ 4 * #cd := by
      calc ∑ p ∈ cd, #(S p.1 ∩ S p.2)
          ≤ ∑ _p ∈ cd, 4 := by
            refine 𝓐 fun p hp => ?_
            rcases 𝒝.1 hp with ⟨hpO, hU⟩
            rcases 𝒨.1 hpO with ⟨h1, h2, hne⟩
            exact cx hv au h1 h2 hne hU
        _ = 4 * #cd := by rw [𝒵, smul_eq_mul, mul_comm]
    exact 𝕨 hLsum mu
  have jz := fv A S
  rw [hS1] at jz
  have hdj : Disjoint R4 S4 := by
    rw [𝒠]
    intro g hg1 hg2
    rcases 𝓄.1 hg1 with ⟨z, hz, hgS⟩
    rcases 𝒡.1 hgS with ⟨P, hP, rfl⟩
    rcases 𝒡.1 hg2 with ⟨Q, hQ, fg⟩
    exact cn hv hz hP hQ fg.symm
  have be : R4 ∪ S4 ⊆ A + A + A + A := by
    intro g hg
    rcases 𝒻.1 hg with hg | hg
    · rcases 𝓄.1 hg with ⟨z, hz, hgS⟩
      rcases 𝒡.1 hgS with ⟨P, hP, rfl⟩
      obtain ⟨u, huP⟩ := 𝒧.1 (by rw [(𝒞.1 hP).2]; omega)
      obtain ⟨v, hvu, bl⟩ := ac (𝒞.1 hP).2 huP
      have huA : u ∈ A := (𝒞.1 hP).1 huP
      have hvA : v ∈ A := (𝒞.1 hP).1 (by rw [bl]; simp)
      rw [bl, 𝒪 hvu.symm]
      have h1 : z + z ∈ A + A := 𝓃.2 ⟨z, hz, z, hz, rfl⟩
      have h2 : z + z + u ∈ A + A + A := 𝓃.2 ⟨z + z, h1, u, huA, rfl⟩
      exact 𝓃.2 ⟨z + z + u, h2, v, hvA, by ring⟩
    · rcases 𝒡.1 hg with ⟨Q, hQ, rfl⟩
      rw [𝒞] at hQ
      obtain ⟨a1, ha1⟩ := 𝒧.1 (by omega : 0 < #Q)
      have hQ1 : #(Q.erase a1) = 3 := by rw [𝒣 ha1, hQ.2]
      obtain ⟨a2, ha2⟩ := 𝒧.1 (by omega : 0 < #(Q.erase a1))
      have hQ2 : #((Q.erase a1).erase a2) = 2 := by
        rw [𝒣 ha2, hQ1]
      obtain ⟨a3, ha3⟩ := 𝒧.1 (by omega : 0 < #((Q.erase a1).erase a2))
      obtain ⟨a4, h43, ee⟩ := ac hQ2 ha3
      have h21 : a2 ≠ a1 := (𝒜.1 ha2).1
      have h32 : a3 ≠ a2 := (𝒜.1 ha3).1
      have h31 : a3 ≠ a1 := (𝒜.1 (𝒜.1 ha3).2).1
      have ha4m : a4 ∈ (Q.erase a1).erase a2 := by rw [ee]; simp
      have h42 : a4 ≠ a2 := (𝒜.1 ha4m).1
      have h41 : a4 ≠ a1 := (𝒜.1 (𝒜.1 ha4m).2).1
      have dd : Q = insert a1 (insert a2 {a3, a4}) := by
        rw [← ee, 𝓒 ha2, 𝓒 ha1]
      have hsumQ : ∑ x ∈ Q, x = a1 + a2 + a3 + a4 := by
        rw [dd, 𝒾 (by simp [h21.symm, h31.symm, h41.symm]), 𝒾 (by simp [h32.symm, h42.symm]), 𝒪 h43.symm]
        ring
      rw [hsumQ]
      have hA1 : a1 ∈ A := hQ.1 ha1
      have hA2 : a2 ∈ A := hQ.1 (𝒜.1 ha2).2
      have hA3 : a3 ∈ A := hQ.1 (𝒜.1 (𝒜.1 ha3).2).2
      have hA4 : a4 ∈ A := hQ.1 (𝒜.1 (𝒜.1 ha4m).2).2
      exact 𝓃.2 ⟨a1 + a2 + a3,
        𝓃.2 ⟨a1 + a2, 𝓃.2 ⟨a1, hA1, a2, hA2, rfl⟩, a3, hA3, rfl⟩,
        a4, hA4, rfl⟩
  have h4A : #R4 + (#A).choose 4 ≤ #(A + A + A + A) := by
    rw [← av hv 4]
    change #R4 + #S4 ≤ #(A + A + A + A)
    rw [← 𝒰 hdj]
    exact 𝒱 be
  have kq : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [𝓸, 𝓹]
    exact (𝓲 #A).two_dvd
  have pt : 6 * (#A).choose 3 = #A * (#A - 1) * (#A - 2) := by
    have h := Nat.choose_succ_right_eq #A 2
    have h2 := kq
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, #A = m + 5 := ⟨#A - 5, by omega⟩
  rw [hm] at hLU lf jz h4A kq pt ⊢
  have h1 : m + 5 - 1 = m + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  have h5 : m + 5 - 5 = m := by omega
  rw [h1] at hLU lf jz kq pt
  rw [h2] at pt
  rw [h5]
  nlinarith
end Sum3AndSum4
section BalancedUEdges
lemma ax {M : ℕ} (hM : 0 < M) (a b : Zm (2 * M)) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  rw [𝖑, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]
lemma df {M : ℕ} (hM : 0 < M) (x : Zm (2 * M)) :
    (2 * x).val % 2 = 0 := by
  have : 2 * x = x + x := two_mul x
  rw [this, ax hM]
  omega
lemma aw {M : ℕ} : (2 : Zm (2 * M)) * (M : Zm (2 * M)) = 0 := by
  calc (2 : Zm (2 * M)) * (M : Zm (2 * M))
      = ((2 * M : ℕ) : Zm (2 * M)) := by push_cast; rfl
    _ = 0 := 𝕛 (2 * M)
lemma ck {M : ℕ} (hM : 0 < M) (x y : Zm (2 * M)) :
    2 * x = 2 * y ↔ x = y \/ x = y + (M : Zm (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  constructor
  · intro h
    have hz : (2 : Zm (2 * M)) * (x - y) = 0 := by linear_combination h
    have hv0 : ((2 * (x - y).val : ℕ) : Zm (2 * M)) = 0 := by
      rw [𝕊, Nat.cast_ofNat, 𝓘]; exact hz
    have hdvd : 2 * M ∣ 2 * (x - y).val := (𝓦 _ _).1 hv0
    have hMdvd : M ∣ (x - y).val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 hdvd
    have hlt : (x - y).val < 2 * M := 𝔋 (x - y)
    rcases hMdvd with ⟨k, hk⟩
    have hk2 : k = 0 \/ k = 1 := by
      rcases k with _ | _ | k
      · left; rfl
      · right; rfl
      · exfalso; nlinarith
    rcases hk2 with rfl | rfl
    · left
      have h0 : x - y = 0 := by
        apply 𝓠; simp [hk]
      linear_combination h0
    · right
      have yh : (M : Zm (2 * M)).val = M := by
        rw [𝕟, 𝔊 (by omega)]
      have h1 : x - y = (M : Zm (2 * M)) := by
        apply 𝓠; rw [hk, mul_one, yh]
      linear_combination h1
  · rintro (rfl | rfl)
    · rfl
    · linear_combination aw (M := M)
lemma ho {M : ℕ} (hM : 0 < M) : (M : Zm (2 * M)) ≠ 0 := by
  intro h
  have hd := (𝓦 M (2 * M)).1 h
  have hle := 𝕩 hM hd
  omega
lemma ce {N : ℕ} [NeZero N] (S : Fs (Zm N × Zm N))
    (hinv : ∀ p ∈ S, p.swap ∈ S /\ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [𝒠]; intro p h1 h2
    have a1 := (𝒝.1 h1).2; have a2 := (𝒝.1 h2).2; omega
  have xb : S1 ∪ S2 = S := by
    ext p; simp only [𝒻, 𝒝, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have acq : p.1.val ≠ p.2.val := fun hv => hne (𝓠 N hv)
      rcases lt_or_gt_of_ne acq with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩; simp only [𝒝, 𝒡, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩; exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  refine ⟨#S1, ?_⟩
  rw [← xb, 𝒰 hdj, heq, 𝒩 S1 Prod.swap_injective]
lemma dh {α : Type*} [DecidableEq α]
    (F : Fs (Fs α)) (h2 : ∀ E ∈ F, #E = 2)
    (hint : ∀ E1 ∈ F, ∀ E2 ∈ F, ¬ Disjoint E1 E2) :
    #F ≤ 3 \/ ∃ w : α, ∀ E ∈ F, w ∈ E := by
  classical
  by_cases hle : #F ≤ 3
  · exact Or.inl hle
  right
  obtain ⟨E1, hE1, E2, hE2, h12⟩ := 𝒺.1 (by omega : 1 < #F)
  rcases 𝒢.1 (hint E1 hE1 E2 hE2) with ⟨w, hw1, hw2⟩
  obtain ⟨x1, hx1w, hE1eq⟩ := ac (h2 E1 hE1) hw1
  obtain ⟨x2, hx2w, hE2eq⟩ := ac (h2 E2 hE2) hw2
  have td : x1 ≠ x2 := fun h => h12 (by rw [hE1eq, hE2eq, h])
  refine ⟨w, fun E hE => ?_⟩
  by_contra hwnE
  have hx1E : x1 ∈ E := by
    rcases 𝒢.1 (hint E hE E1 hE1) with ⟨z, hzE, hz1⟩
    rw [hE1eq] at hz1; simp at hz1
    rcases hz1 with rfl | rfl
    · exact absurd hzE hwnE
    · exact hzE
  have hx2E : x2 ∈ E := by
    rcases 𝒢.1 (hint E hE E2 hE2) with ⟨z, hzE, hz2⟩
    rw [hE2eq] at hz2; simp at hz2
    rcases hz2 with rfl | rfl
    · exact absurd hzE hwnE
    · exact hzE
  have qh : E = {x1, x2} := by
    symm; apply 𝒤
    · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    · rw [𝒲 td, h2 E hE]
  have be : F ⊆ {E1, E2, E} := by
    intro G hG
    simp only [𝒦, 𝒥]
    by_cases hwG : w ∈ G
    · rcases 𝒢.1 (hint G hG E hE) with ⟨z, hzG, hzE⟩
      rw [qh] at hzE; simp at hzE
      rcases hzE with rfl | rfl
      · left; rw [hE1eq]; symm; apply 𝒤
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
        · rw [𝒲 hx1w.symm, h2 G hG]
      · right; left; rw [hE2eq]; symm; apply 𝒤
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
        · rw [𝒲 hx2w.symm, h2 G hG]
    · right; right
      have hx1G : x1 ∈ G := by
        rcases 𝒢.1 (hint G hG E1 hE1) with ⟨z, hzG, hz1⟩
        rw [hE1eq] at hz1; simp at hz1
        rcases hz1 with rfl | rfl; exact absurd hzG hwG; exact hzG
      have hx2G : x2 ∈ G := by
        rcases 𝒢.1 (hint G hG E2 hE2) with ⟨z, hzG, hz2⟩
        rw [hE2eq] at hz2; simp at hz2
        rcases hz2 with rfl | rfl; exact absurd hzG hwG; exact hzG
      rw [qh]; symm; apply 𝒤
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [𝒲 td, h2 G hG]
  have wo : #F ≤ 3 := le_trans (𝒱 be) (by
    calc #({E1, E2, E} : Fs _) ≤ #({E2, E} : Fs _) + 1 := 𝔣 _ _
      _ ≤ 2 + 1 := 𝔌 𝓳 1
      _ = 3 := rfl)
  omega
lemma gb {α : Type*} [DecidableEq α]
    (F : Fs (Fs α)) (P Q : Fs α) (hP : #P = 2) (hQ : #Q = 2) (hdjPQ : Disjoint P Q)
    (h2 : ∀ E ∈ F, #E = 2)
    (hmeets : ∀ E ∈ F, ¬ Disjoint E P /\ ¬ Disjoint E Q)
    (hint : ∀ E1 ∈ F, ∀ E2 ∈ F, ¬ Disjoint E1 E2) :
    #F ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨E1, hE1, E2, hE2, h12⟩ := 𝒺.1 (by omega : 1 < #F)
  obtain ⟨E3, hE3⟩ := 𝒧.1 (by
    have : #((F.erase E1).erase E2) = #F - 2 := by
      rw [𝒣 (𝒜.2 ⟨h12.symm, hE2⟩), 𝒣 hE1]; omega
    omega : 0 < #((F.erase E1).erase E2))
  have h32 : E3 ≠ E2 := (𝒜.1 hE3).1
  have h31 : E3 ≠ E1 := (𝒜.1 (𝒜.1 hE3).2).1
  have hE3M : E3 ∈ F := (𝒜.1 (𝒜.1 hE3).2).2
  have qq : ∀ E0 ∈ F, ∃ p ∈ P, ∃ q ∈ Q, E0 = {p, q} := by
    intro E0 hE0
    rcases 𝒢.1 (hmeets E0 hE0).1 with ⟨p, hpE, hpP⟩
    rcases 𝒢.1 (hmeets E0 hE0).2 with ⟨q, hqE, hqQ⟩
    have hpq : p ≠ q := fun h => 𝒠.1 hdjPQ hpP (h ▸ hqQ)
    refine ⟨p, hpP, q, hqQ, ?_⟩
    symm; apply 𝒤
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [𝒲 hpq, h2 E0 hE0]
  obtain ⟨p1, hp1, q1, hq1, hE1eq⟩ := qq E1 hE1
  obtain ⟨p2, hp2, q2, hq2, hE2eq⟩ := qq E2 hE2
  obtain ⟨p3, hp3, q3, hq3, hE3eq⟩ := qq E3 hE3M
  have wl : ∀ {pa qa pb qb}, pa ∈ P -> qa ∈ Q -> pb ∈ P -> qb ∈ Q ->
      ¬ Disjoint ({pa, qa} : Fs _) ({pb, qb} : Fs _) -> pa = pb \/ qa = qb := by
    intro pa qa pb qb hpa hqa hpb hqb hnd
    rcases 𝒢.1 hnd with ⟨x, hx1, hx2⟩
    simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact Or.inl rfl
    · exact absurd hqb (𝒠.1 hdjPQ hpa)
    · exact absurd hqa (𝒠.1 hdjPQ hpb)
    · exact Or.inr rfl
  have m12 := wl hp1 hq1 hp2 hq2 (hE1eq ▸ hE2eq ▸ hint E1 hE1 E2 hE2)
  have m13 := wl hp1 hq1 hp3 hq3 (hE1eq ▸ hE3eq ▸ hint E1 hE1 E3 hE3M)
  have m23 := wl hp2 hq2 hp3 hq3 (hE2eq ▸ hE3eq ▸ hint E2 hE2 E3 hE3M)
  have acb : ∀ {S : Fs α}, #S = 2 ->
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y \/ x = z \/ y = z := by
    intro S hS x hx y hy z hz
    obtain ⟨w, _, hSeq⟩ := ac hS hx
    rw [hSeq] at hy hz; simp at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
  rcases m12 with hp12 | hq12
  · have om : q1 ≠ q2 := fun h => h12 (by rw [hE1eq, hE2eq, hp12, h])
    rcases acb hQ q1 hq1 q2 hq2 q3 hq3 with h | h | h
    · exact om h
    · have hp31 : p3 ≠ p1 := fun hp => h31 (by rw [hE3eq, hE1eq, hp, h])
      rcases m23 with hp23 | hq23
      · exact hp31 (hp23.symm.trans hp12.symm)
      · exact om (h.trans hq23.symm)
    · have hp32 : p3 ≠ p2 := fun hp => h32 (by rw [hE3eq, hE2eq, hp, h])
      rcases m13 with hp13 | hq13
      · exact hp32 (hp13.symm.trans hp12)
      · exact om (hq13.trans h.symm)
  · have oo : p1 ≠ p2 := fun h => h12 (by rw [hE1eq, hE2eq, h, hq12])
    rcases acb hP p1 hp1 p2 hp2 p3 hp3 with h | h | h
    · exact oo h
    · have hq31 : q3 ≠ q1 := fun hq => h31 (by rw [hE3eq, hE1eq, h, hq])
      rcases m23 with hp23 | hq23
      · exact oo (h.trans hp23.symm)
      · exact hq31 (hq23.symm.trans hq12.symm)
    · have hq32 : q3 ≠ q2 := fun hq => h32 (by rw [hE3eq, hE2eq, h, hq])
      rcases m13 with hp13 | hq13
      · exact oo (hp13.trans h.symm)
      · exact hq32 (hq13.symm.trans hq12)
lemma ga (e o : ℕ) (he : 2 ≤ e) (heo : e ≤ o) (h6 : 6 ≤ e + o) :
    (e + o) * (e + o - 1) = e * (e - 1) + o * (o - 1) + 2 * e * o /\
      max 9 (2 * o + 1) + (2 * (e + o) - 5) ≤ 2 * e * o := by
  constructor
  · have h1 : e * (e - 1) + e = e * e := by
      cases e with | zero => simp | succ k => simp [𝓯]
    have h2 : o * (o - 1) + o = o * o := by
      cases o with | zero => simp | succ k => simp [𝓯]
    have h3 : (e + o) * (e + o - 1) + (e + o) = (e + o) * (e + o) := by
      cases h : e + o with | zero => simp | succ k => simp [𝓯]
    nlinarith
  · by_cases he2 : e = 2
    · subst he2
      have ho4 : 4 ≤ o := by omega
      rw [max_eq_right (by omega : 9 ≤ 2 * o + 1)]
      omega
    · have he3 : 3 ≤ e := by omega
      have ho3 : 3 ≤ o := by omega
      have gx : 3 * o ≤ e * o := Nat.mul_le_mul_right o he3
      have hprod2 : 2 * e * o ≥ 2 * o + 2 * e + 2 * o := by nlinarith
      rcases le_total 9 (2 * o + 1) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
lemma balanced_U_ord_lower_bound {M : ℕ} (hM : 0 < M) {A : Fs (Zm (2 * M))}
    (hv : IsValidMod A) (au : 𝒼 (fun x => 2 * x) (A : Set (Zm (2 * M))))
    (hn6 : 6 ≤ #A)
    (he2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (ho2 : 2 ≤ #(A.filter fun a => a.val % 2 = 1)) :
    2 * #A - 4 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  wlog hle_eo : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1) generalizing A
  · let A' := A.image (fun x => x + (1 : Zm (2 * M)))
    have nu : 𝓙 (fun x : Zm (2 * M) => x + 1) := fun a b h => by linear_combination h
    have dp' : #A' = #A := 𝒩 A nu
    have hv' : IsValidMod A' := cu hv 1
    have au' : 𝒼 (fun x => 2 * x) (A' : Set (Zm (2 * M))) := by
      intro x hx y hy hxy
      rcases 𝒡.1 hx with ⟨a, ha, rfl⟩
      rcases 𝒡.1 hy with ⟨b, hb, rfl⟩
      have hab := au ha hb (by linear_combination hxy)
      rw [hab]
    have hval1 : (1 : Zm (2 * M)).val % 2 = 1 := by
      rw [𝖐, 𝔊 (by omega : 1 < 2 * M)]
    have hsw0 : #(A'.filter fun a => a.val % 2 = 0) = #(A.filter fun a => a.val % 2 = 1) := by
      have : A'.filter (fun a => a.val % 2 = 0) = (A.filter fun a => a.val % 2 = 1).image (· + 1) := by
        ext x; simp only [𝒝, 𝒡, A']
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx0⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [ax hM] at hx0; omega
        · rintro ⟨a, ⟨ha, ha1⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rw [ax hM]; omega
      rw [this, 𝒩 _ nu]
    have hsw1 : #(A'.filter fun a => a.val % 2 = 1) = #(A.filter fun a => a.val % 2 = 0) := by
      have : A'.filter (fun a => a.val % 2 = 1) = (A.filter fun a => a.val % 2 = 0).image (· + 1) := by
        ext x; simp only [𝒝, 𝒡, A']
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx1⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [ax hM] at hx1; omega
        · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rw [ax hM]; omega
      rw [this, 𝒩 _ nu]
    have hUeq : #(A'.offDiag.filter fun p => ¬ ∃ u ∈ A', ∃ v ∈ A', 2 * (p.1 - p.2) = u - v) =
        #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
      have hbi : (A'.offDiag.filter fun p => ¬ ∃ u ∈ A', ∃ v ∈ A', 2 * (p.1 - p.2) = u - v) =
          (A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v).image
            (fun p => (p.1 + 1, p.2 + 1)) := by
        ext ⟨x, y⟩; simp only [𝒝, 𝒨, 𝒡, A']
        constructor
        · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩, hU⟩
          refine ⟨(a, b), ⟨⟨ha, hb, fun h => hne (by dsimp at h; rw [h])⟩, ?_⟩, rfl⟩
          rintro ⟨u, hu, v, hvA, heq⟩
          exact hU ⟨u + 1, ⟨u, hu, rfl⟩, v + 1, ⟨v, hvA, rfl⟩, by linear_combination heq⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb, hne⟩, hU⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hne (nu h)⟩, ?_⟩
          rintro ⟨u, ⟨u0, hu0, rfl⟩, v, ⟨v0, hv0, rfl⟩, ii⟩
          exact hU ⟨u0, hu0, v0, hv0, by linear_combination ii⟩
      rw [hbi, 𝒩 _ (fun p q h =>
        Prod.ext (nu (Prod.mk.inj h).1) (nu (Prod.mk.inj h).2))]
    have hres := this hv' au' (by omega) (by omega) (by omega) (by omega)
    rw [dp', hUeq] at hres
    exact hres
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hEO_dj : Disjoint E O := by
    rw [𝒠]; intro x h1 h2
    have a1 := (𝒝.1 h1).2; have a2 := (𝒝.1 h2).2; omega
  have aas : E ∪ O = A := by
    ext x; simp only [𝒻, 𝒝, E, O]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; rcases 𝓬 x.val with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have aar : #E + #O = #A := by rw [← 𝒰 hEO_dj, aas]
  let P_L : Zm (2 * M) × Zm (2 * M) -> Prop :=
    fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let bh := A.offDiag.filter P_L
  let cd := A.offDiag.filter (fun p => ¬ P_L p)
  have hLU : #bh + #cd = #A * (#A - 1) := by
    have h1 := 𝒶 (s := A.offDiag) P_L
    change #bh + #cd = #A.offDiag at h1
    rw [𝓏, ds] at h1
    exact h1
  let acc := E.offDiag ∪ O.offDiag
  let eo := acc.image (fun p => p.1 - p.2)
  have hDeven_card : #eo ≤ #E * (#E - 1) + #O * (#O - 1) := by
    calc #eo ≤ #acc := 𝓶
      _ ≤ #E.offDiag + #O.offDiag := 𝔨 _ _
      _ = #E * (#E - 1) + #O * (#O - 1) := by
        rw [𝓏, 𝓏]
        have h1 : #E * #E - #E = #E * (#E - 1) := by
          cases h : #E with
          | zero => simp
          | succ k => simp [𝓯]
        have h2 : #O * #O - #O = #O * (#O - 1) := by
          cases h : #O with
          | zero => simp
          | succ k => simp [𝓯]
        rw [h1, h2]
  let f : Zm (2 * M) × Zm (2 * M) -> Zm (2 * M) := fun p => 2 * (p.1 - p.2)
  have zq : ∀ p ∈ bh, f p ∈ eo := by
    intro p hp
    rcases 𝒝.1 hp with ⟨hpO, ⟨u, hu, v, hvA, heq⟩⟩
    rcases 𝒨.1 hpO with ⟨hp1, hp2, hne⟩
    have huv : u ≠ v := by
      intro h; subst h; exact hne (au hp1 hp2 (by linear_combination heq))
    have zj : u.val % 2 = v.val % 2 := by
      have h1 : u = v + 2 * (p.1 - p.2) := by linear_combination -heq
      have h2 := ax hM v (2 * (p.1 - p.2))
      have h3 := df hM (p.1 - p.2)
      rw [← h1] at h2; omega
    refine 𝒡.2 ⟨(u, v), ?_, heq.symm⟩
    rcases 𝓬 u.val with h0 | h1
    · exact 𝓛 _ (𝒨.2
        ⟨𝒝.2 ⟨hu, h0⟩, 𝒝.2 ⟨hvA, zj.symm.trans h0⟩, huv⟩)
    · exact 𝔝 _ (𝒨.2
        ⟨𝒝.2 ⟨hu, h1⟩, 𝒝.2 ⟨hvA, zj.symm.trans h1⟩, huv⟩)
  have wr : ∀ d ∈ eo, #(bh.filter fun p => f p = d) ≤ 2 := by
    intro d _
    let Fib := bh.filter fun p => f p = d
    change #Fib ≤ 2
    by_contra hgt
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := 𝒺.1 (by omega : 1 < #Fib)
    obtain ⟨p3, hp3⟩ := 𝒧.1 (by
      have : #((Fib.erase p1).erase p2) = #Fib - 2 := by
        rw [𝒣 (𝒜.2 ⟨h12.symm, hp2⟩), 𝒣 hp1]; omega
      omega : 0 < #((Fib.erase p1).erase p2))
    have h32 : p3 ≠ p2 := (𝒜.1 hp3).1
    have h31 : p3 ≠ p1 := (𝒜.1 (𝒜.1 hp3).2).1
    have adc : p3 ∈ Fib := (𝒜.1 (𝒜.1 hp3).2).2
    have ij : ∀ q1 q2 : Zm (2 * M) × Zm (2 * M), q1 ∈ Fib -> q2 ∈ Fib -> q1 ≠ q2 ->
        q1.1 - q1.2 ≠ q2.1 - q2.2 := by
      intro q1 q2 hq1 hq2 hne heq
      have o1 := 𝒨.1 (𝒝.1 (𝒝.1 hq1).1).1
      have o2 := 𝒨.1 (𝒝.1 (𝒝.1 hq2).1).1
      have hdi := fj hv au o1.1 o1.2.1 o2.1 o2.2.1 o1.2.2 heq
      exact hne (Prod.ext hdi.1 hdi.2)
    have hf1 : f p1 = d := (𝒝.1 hp1).2
    have hf2 : f p2 = d := (𝒝.1 hp2).2
    have hf3 : f p3 = d := (𝒝.1 adc).2
    have h12M : p2.1 - p2.2 = p1.1 - p1.2 + (M : Zm (2 * M)) :=
      ((ck hM _ _).1 (hf2.trans hf1.symm)).resolve_left (ij p2 p1 hp2 hp1 h12.symm)
    have h13M : p3.1 - p3.2 = p1.1 - p1.2 + (M : Zm (2 * M)) :=
      ((ck hM _ _).1 (hf3.trans hf1.symm)).resolve_left (ij p3 p1 adc hp1 h31)
    exact ij p2 p3 hp2 adc h32.symm (h12M.trans h13M.symm)
  let T2 := eo.filter fun d => #(bh.filter fun p => f p = d) = 2
  have hL_le_Deven_T2 : #bh ≤ #eo + #T2 := by
    have pm : #bh = ∑ d ∈ eo, #(bh.filter fun p => f p = d) := by
      rw [← 𝔂]
      · congr 1; ext p; simp only [𝓄, 𝒝]
        exact ⟨fun hp => ⟨f p, zq p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro d1 _ d2 _ hne
        rw [𝔡, 𝒠]; intro p h1 h2
        exact hne ((𝒝.1 h1).2.symm.trans (𝒝.1 h2).2)
    rw [pm]
    have zn : ∑ d ∈ eo, #(bh.filter fun p => f p = d) ≤
        ∑ d ∈ eo, (1 + if #(bh.filter fun p => f p = d) = 2 then (1 : ℕ) else 0) := by
      refine 𝓐 fun d hd => ?_
      have := wr d hd
      split_ifs <;> omega
    calc ∑ d ∈ eo, #(bh.filter fun p => f p = d)
        ≤ ∑ d ∈ eo, (1 + if #(bh.filter fun p => f p = d) = 2 then (1 : ℕ) else 0) := zn
      _ = #eo + #T2 := by
        rw [𝒴, 𝒵, smul_eq_mul, mul_one,
          ← 𝓆, 𝒵, smul_eq_mul, mul_one]
  let Q_M := (A.offDiag ×ˢ A.offDiag).filter fun pq =>
    pq.1.1 + pq.2.2 = pq.2.1 + pq.1.2 + (M : Zm (2 * M))
  have ru : 2 * #T2 ≤ #Q_M := by
    let gk : Zm (2 * M) -> Fs ((Zm (2 * M) × Zm (2 * M)) × (Zm (2 * M) × Zm (2 * M))) :=
      fun d => (bh.filter fun p => f p = d).offDiag
    have xg : ∀ d ∈ T2, #(gk d) = 2 := by
      intro d hd
      have h2 : #(bh.filter fun p => f p = d) = 2 := (𝒝.1 hd).2
      dsimp [gk]; rw [𝓏, h2]
    have aee : Set.PairwiseDisjoint (T2 : Set (Zm (2 * M))) gk := by
      intro d1 _ d2 _ hne
      rw [𝔡, 𝒠]
      intro pq h1 h2
      have hf1 : f pq.1 = d1 := (𝒝.1 (𝒨.1 h1).1).2
      have hf2 : f pq.1 = d2 := (𝒝.1 (𝒨.1 h2).1).2
      exact hne (hf1.symm.trans hf2)
    have ze : T2.biUnion gk ⊆ Q_M := by
      intro pq hpq
      rcases 𝓄.1 hpq with ⟨d, _, ig⟩
      rcases 𝒨.1 ig with ⟨hp1, hp2, hne⟩
      have h1O := (𝒝.1 (𝒝.1 hp1).1).1
      have h2O := (𝒝.1 (𝒝.1 hp2).1).1
      have hf1 : f pq.1 = d := (𝒝.1 hp1).2
      have hf2 : f pq.2 = d := (𝒝.1 hp2).2
      have ij : pq.1.1 - pq.1.2 ≠ pq.2.1 - pq.2.2 := by
        intro heq
        have o1 := 𝒨.1 h1O
        have o2 := 𝒨.1 h2O
        have hdi := fj hv au o1.1 o1.2.1 o2.1 o2.2.1 o1.2.2 heq
        exact hne (Prod.ext hdi.1 hdi.2)
      have hMdiff := ((ck hM _ _).1 (hf1.trans hf2.symm)).resolve_left ij
      exact 𝒝.2 ⟨𝓋.2 ⟨h1O, h2O⟩, by linear_combination hMdiff⟩
    calc 2 * #T2 = ∑ _d ∈ T2, 2 := by rw [𝒵, smul_eq_mul, mul_comm]
      _ = ∑ d ∈ T2, #(gk d) := (𝒸 rfl xg).symm
      _ = #(T2.biUnion gk) := (𝔂 aee).symm
      _ ≤ #Q_M := 𝒱 ze
  let Q0 := Q_M.filter fun pq => pq.1.1 = pq.2.2 /\ pq.2.1 = pq.1.2
  let Q1a := Q_M.filter fun pq => pq.1.1 = pq.2.2 /\ pq.2.1 ≠ pq.1.2
  let Q1b := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2 /\ pq.2.1 = pq.1.2
  let Q2 := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2 /\ pq.2.1 ≠ pq.1.2
  have hQM_part : #Q_M = #Q0 + #Q1a + #Q1b + #Q2 := by
    have h1 := 𝒶 (s := Q_M) (fun pq => pq.1.1 = pq.2.2)
    have h2 := 𝒶
      (s := Q_M.filter fun pq => pq.1.1 = pq.2.2) (fun pq => pq.2.1 = pq.1.2)
    have h3 := 𝒶
      (s := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2) (fun pq => pq.2.1 = pq.1.2)
    have e0 : ((Q_M.filter fun pq => pq.1.1 = pq.2.2).filter fun pq => pq.2.1 = pq.1.2) = Q0 := by
      ext pq; simp [Q0, and_assoc]
    have e1a : ((Q_M.filter fun pq => pq.1.1 = pq.2.2).filter fun pq => ¬ pq.2.1 = pq.1.2) = Q1a := by
      ext pq; simp [Q1a, and_assoc]
    have e1b : ((Q_M.filter fun pq => pq.1.1 ≠ pq.2.2).filter fun pq => pq.2.1 = pq.1.2) = Q1b := by
      ext pq; simp [Q1b, and_assoc]
    have e2 : ((Q_M.filter fun pq => pq.1.1 ≠ pq.2.2).filter fun pq => ¬ pq.2.1 = pq.1.2) = Q2 := by
      ext pq; simp [Q2, and_assoc]
    change #(Q_M.filter fun pq => pq.1.1 = pq.2.2) + #(Q_M.filter fun pq => pq.1.1 ≠ pq.2.2) = #Q_M at h1
    rw [e0, e1a] at h2; rw [e1b, e2] at h3; omega
  have hQ0_le2 : #Q0 ≤ 2 := by
    by_cases h0e : Q0 = ∅
    · simp [h0e]
    obtain ⟨r0, hr0⟩ := 𝔵.2 h0e
    have be : Q0 ⊆ {r0, (r0.2, r0.1)} := by
      intro r hr
      simp only [𝒦, 𝒥]
      have aax := (𝒝.1 (𝒝.1 hr0).1).2
      have h0c := (𝒝.1 hr0).2
      have h1eq := (𝒝.1 (𝒝.1 hr).1).2
      have h1c := (𝒝.1 hr).2
      have ym : 2 * (r.1.1 - r.1.2) = 2 * (r0.1.1 - r0.1.2) := by
        rw [← h0c.1, h0c.2] at aax; rw [← h1c.1, h1c.2] at h1eq
        linear_combination h1eq - aax
      have hrO := 𝒨.1 (𝓋.1 (𝒝.1 (𝒝.1 hr).1).1).1
      have zf := 𝒨.1 (𝓋.1 (𝒝.1 (𝒝.1 hr0).1).1).1
      rcases (ck hM _ _).1 ym with heq | heq
      · left
        have hdi := fj hv au hrO.1 hrO.2.1 zf.1 zf.2.1 hrO.2.2 heq
        exact Prod.ext (Prod.ext hdi.1 hdi.2)
          (Prod.ext (by rw [h1c.2, h0c.2, hdi.2]) (by rw [← h1c.1, ← h0c.1, hdi.1]))
      · right
        have hrev : r.1.1 - r.1.2 = r0.1.2 - r0.1.1 := by
          rw [← h0c.1, h0c.2] at aax
          linear_combination heq + aax + aw (M := M)
        have hdi := fj hv au hrO.1 hrO.2.1 zf.2.1 zf.1 hrO.2.2 hrev
        exact Prod.ext
          (Prod.ext (by dsimp; rw [h0c.2]; exact hdi.1) (by dsimp; rw [← h0c.1]; exact hdi.2))
          (Prod.ext (by dsimp; rw [h1c.2]; exact hdi.2) (by dsimp; rw [← h1c.1]; exact hdi.1))
    exact le_trans (𝒱 be) 𝓳
  let fk := (A.powersetCard 2).filter fun E => ∃ y ∈ A, y ∉ E /\ 2 * y = ∑ x ∈ E, x + (M : Zm (2 * M))
  have hQ1a_le : #Q1a ≤ 2 * #fk := by
    have qz : ∀ pq ∈ Q1a, ({pq.2.1, pq.1.2} : Fs (Zm (2 * M))) ∈ fk := by
      intro pq hpq
      rcases 𝒝.1 hpq with ⟨hQM, eg, dc⟩
      rcases 𝒝.1 hQM with ⟨gx, bk⟩
      rcases 𝓋.1 gx with ⟨hO1, hO2⟩
      rcases 𝒨.1 hO1 with ⟨hp1, hq1, eu⟩
      rcases 𝒨.1 hO2 with ⟨hp2, hq2, dc'⟩
      refine 𝒝.2 ⟨𝒞.2 ⟨?_, 𝒲 dc⟩,
        pq.1.1, hp1, ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [𝒦, 𝒥, not_or]
        exact ⟨by rw [eg]; exact dc'.symm, eu⟩
      · rw [𝒪 dc]; rw [← eg] at bk; linear_combination bk
    have pm : #Q1a = ∑ E ∈ fk, #(Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Fs _) = E) := by
      rw [← 𝔂]
      · congr 1; ext pq; simp only [𝓄, 𝒝]
        exact ⟨fun h => ⟨{pq.2.1, pq.1.2}, qz pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro E1 _ E2 _ hne
        rw [𝔡, 𝒠]; intro pq h1 h2
        exact hne ((𝒝.1 h1).2.symm.trans (𝒝.1 h2).2)
    rw [pm]
    calc ∑ E ∈ fk, #(Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Fs _) = E)
        ≤ ∑ _E ∈ fk, 2 := by
          refine 𝓐 fun E hE => ?_
          rcases 𝒝.1 hE with ⟨hE2, y0, hy0A, _, hy0eq⟩
          obtain ⟨u1, hu1⟩ := 𝒧.1 (by rw [(𝒞.1 hE2).2]; omega)
          obtain ⟨u2, hu21, qh⟩ := ac (𝒞.1 hE2).2 hu1
          have be : (Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Fs _) = E) ⊆
              {((y0, u1), (u2, y0)), ((y0, u2), (u1, y0))} := by
            intro pq hpq
            rcases 𝒝.1 hpq with ⟨hQ1, ml⟩
            rcases 𝒝.1 hQ1 with ⟨hQM, eg, dc⟩
            rcases 𝒝.1 hQM with ⟨gx, bk⟩
            have wg : pq.1.1 ∈ A := (𝒨.1 (𝓋.1 gx).1).1
            have rz : pq.1.1 = y0 := by
              apply au wg hy0A
              rw [← eg] at bk
              have hsp : ∑ x ∈ E, x = pq.2.1 + pq.1.2 := by rw [← ml, 𝒪 dc]
              linear_combination bk - hsp - hy0eq
            have hm1 : pq.2.1 ∈ E := by rw [← ml]; simp
            have hm2 : pq.1.2 ∈ E := by rw [← ml]; simp
            rw [qh] at hm1 hm2; simp only [𝒦, 𝒥] at hm1 hm2
            simp only [𝒦, 𝒥]
            rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
            · exact absurd (hm1.trans hm2.symm) dc
            · right; exact Prod.ext (Prod.ext rz hm2) (Prod.ext hm1 (eg.symm.trans rz))
            · left; exact Prod.ext (Prod.ext rz hm2) (Prod.ext hm1 (eg.symm.trans rz))
            · exact absurd (hm1.trans hm2.symm) dc
          exact le_trans (𝒱 be) 𝓳
      _ = 2 * #fk := by rw [𝒵, smul_eq_mul, mul_comm]
  have hQ1b_eq : #Q1b = #Q1a := by
    have hsw : Q1b = Q1a.image Prod.swap := by
      ext ⟨p1, p2⟩
      simp only [𝒝, 𝒡, 𝓋, Q1b, Q1a, Q_M]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, bk⟩, eu, ii⟩
        refine ⟨(p2, p1), ⟨⟨⟨h2, h1⟩, ?_⟩, ii, eu⟩, rfl⟩
        linear_combination -bk - aw (M := M)
      · rintro ⟨⟨q1, q2⟩, ⟨⟨⟨h1, h2⟩, bk⟩, eg, dc⟩, hsw'⟩
        rcases Prod.mk.inj hsw' with ⟨rfl, rfl⟩
        refine ⟨⟨⟨h2, h1⟩, ?_⟩, dc, eg⟩
        linear_combination -bk - aw (M := M)
    rw [hsw, 𝒩 Q1a Prod.swap_injective]
  let fx := ((A.powersetCard 2) ×ˢ (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 /\ ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = (M : Zm (2 * M))
  have hMP_le2 : #fx ≤ 2 :=
    cp hv au (aw (M := M)) fx (fun pq hpq => by
      rcases 𝒝.1 hpq with ⟨gx, hdj, bk⟩
      rcases 𝓋.1 gx with ⟨h1, h2⟩
      exact ⟨h1, h2, hdj, bk⟩)
  have hQ2_le : #Q2 ≤ 4 * #fx := by
    have qz : ∀ pq ∈ Q2, (({pq.2.1, pq.1.2} : Fs (Zm (2 * M))),
        ({pq.1.1, pq.2.2} : Fs (Zm (2 * M)))) ∈ fx := by
      intro pq hpq
      rcases 𝒝.1 hpq with ⟨hQM, eu, dc⟩
      rcases 𝒝.1 hQM with ⟨gx, bk⟩
      rcases 𝓋.1 gx with ⟨hO1, hO2⟩
      rcases 𝒨.1 hO1 with ⟨hp1, hq1, hne_1⟩
      rcases 𝒨.1 hO2 with ⟨hp2, hq2, hne_2⟩
      have hP : ({pq.2.1, pq.1.2} : Fs _) ∈ A.powersetCard 2 :=
        𝒞.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, 𝒲 dc⟩
      have hQ : ({pq.1.1, pq.2.2} : Fs _) ∈ A.powersetCard 2 :=
        𝒞.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, 𝒲 eu⟩
      have cf : ∑ x ∈ ({pq.1.1, pq.2.2} : Fs _), x - ∑ x ∈ ({pq.2.1, pq.1.2} : Fs _), x =
          (M : Zm (2 * M)) := by
        rw [𝒪 eu, 𝒪 dc]; linear_combination bk
      have hdj : Disjoint ({pq.2.1, pq.1.2} : Fs _) ({pq.1.1, pq.2.2} : Fs _) := by
        rw [𝒠]; intro x hx1 hx2
        simp only [𝒦, 𝒥] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · have heq : pq.2.2 = pq.1.2 + (M : Zm (2 * M)) := by rw [← h] at bk; linear_combination bk
          have ym : 2 * pq.2.2 = 2 * pq.1.2 := by
            linear_combination 2 * heq + aw (M := M)
          exact ho hM (by rw [au hq2 hq1 ym] at heq; linear_combination -heq)
        · exact hne_2 h
        · exact hne_1 h.symm
        · have heq : pq.1.1 = pq.2.1 + (M : Zm (2 * M)) := by rw [← h] at bk; linear_combination bk
          have ym : 2 * pq.1.1 = 2 * pq.2.1 := by
            linear_combination 2 * heq + aw (M := M)
          exact ho hM (by rw [au hp1 hp2 ym] at heq; linear_combination -heq)
      exact 𝒝.2 ⟨𝓋.2 ⟨hP, hQ⟩, hdj, cf⟩
    have pm : #Q2 = ∑ PQ ∈ fx,
        #(Q2.filter fun pq => (({pq.2.1, pq.1.2} : Fs _), ({pq.1.1, pq.2.2} : Fs _)) = PQ) := by
      rw [← 𝔂]
      · congr 1; ext pq; simp only [𝓄, 𝒝]
        exact ⟨fun h => ⟨({pq.2.1, pq.1.2}, {pq.1.1, pq.2.2}), qz pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro a _ b _ hne
        rw [𝔡, 𝒠]; intro pq h1 h2
        exact hne ((𝒝.1 h1).2.symm.trans (𝒝.1 h2).2)
    rw [pm]
    calc ∑ PQ ∈ fx, #(Q2.filter fun pq => (({pq.2.1, pq.1.2} : Fs _), ({pq.1.1, pq.2.2} : Fs _)) = PQ)
        ≤ ∑ _PQ ∈ fx, 4 := by
          refine 𝓐 fun PQ hPQ => ?_
          rcases 𝒝.1 hPQ with ⟨gx, _, _⟩
          rcases 𝓋.1 gx with ⟨hP, hQ⟩
          obtain ⟨a1, ha1⟩ := 𝒧.1 (by rw [(𝒞.1 hP).2]; omega)
          obtain ⟨a2, _, bl⟩ := ac (𝒞.1 hP).2 ha1
          obtain ⟨b1, hb1⟩ := 𝒧.1 (by rw [(𝒞.1 hQ).2]; omega)
          obtain ⟨b2, _, dd⟩ := ac (𝒞.1 hQ).2 hb1
          have be : (Q2.filter fun pq => (({pq.2.1, pq.1.2} : Fs _), ({pq.1.1, pq.2.2} : Fs _)) = PQ) ⊆
              {((b1, a1), (a2, b2)), ((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} := by
            intro pq hpq
            rcases 𝒝.1 hpq with ⟨hQ2m, on⟩
            rcases 𝒝.1 hQ2m with ⟨_, eu, dc⟩
            have h1 := (Prod.mk.inj on).1
            have h2 := (Prod.mk.inj on).2
            have sm : pq.2.1 ∈ PQ.1 := by rw [← h1]; simp
            have sn : pq.1.2 ∈ PQ.1 := by rw [← h1]; simp
            have xl : pq.1.1 ∈ PQ.2 := by rw [← h2]; simp
            have xk : pq.2.2 ∈ PQ.2 := by rw [← h2]; simp
            rw [bl] at sm sn; rw [dd] at xl xk
            simp only [𝒦, 𝒥] at sm sn xl xk ⊢
            rcases xl with hb11 | hb11 <;> rcases xk with hb22 | hb22
            · exact absurd (hb11.trans hb22.symm) eu
            · rcases sn with kr | kr <;> rcases sm with ha21 | ha21
              · exact absurd (ha21.trans kr.symm) dc
              · left; exact Prod.ext (Prod.ext hb11 kr) (Prod.ext ha21 hb22)
              · right; left; exact Prod.ext (Prod.ext hb11 kr) (Prod.ext ha21 hb22)
              · exact absurd (ha21.trans kr.symm) dc
            · rcases sn with kr | kr <;> rcases sm with ha21 | ha21
              · exact absurd (ha21.trans kr.symm) dc
              · right; right; left; exact Prod.ext (Prod.ext hb11 kr) (Prod.ext ha21 hb22)
              · right; right; right; exact Prod.ext (Prod.ext hb11 kr) (Prod.ext ha21 hb22)
              · exact absurd (ha21.trans kr.symm) dc
            · exact absurd (hb11.trans hb22.symm) eu
          exact le_trans (𝒱 be) (by
            calc #({((b1, a1), (a2, b2)), ((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Fs _)
                ≤ #({((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Fs _) + 1 := 𝔣 _ _
              _ ≤ #({((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Fs _) + 1 + 1 := 𝔌 (𝔣 _ _) 1
              _ ≤ 2 + 1 + 1 := 𝔌 (𝔌 𝓳 1) 1
              _ = 4 := rfl)
      _ = 4 * #fx := by rw [𝒵, smul_eq_mul, mul_comm]
  have qg : ∀ E1 ∈ fk, ∀ E2 ∈ fk, ¬ Disjoint E1 E2 := by
    intro E1 hE1 E2 hE2 hdj
    rcases 𝒝.1 hE1 with ⟨hE1_2, y1, hy1, _, eg⟩
    rcases 𝒝.1 hE2 with ⟨hE2_2, y2, hy2, _, ii⟩
    have hU4 : E1 ∪ E2 ∈ A.powersetCard 4 := by
      rw [𝒞]
      exact ⟨𝒽 (𝒞.1 hE1_2).1 (𝒞.1 hE2_2).1,
        by rw [𝒰 hdj, (𝒞.1 hE1_2).2,
          (𝒞.1 hE2_2).2]⟩
    apply cr hv hy1 hy2 hU4
    rw [𝓡 hdj]
    linear_combination eg + ii + aw (M := M)
  have hO3 : 3 ≤ #O := by
    change #E ≤ #O at hle_eo
    omega
  have hQM_le : #Q_M ≤ max 18 (2 + 4 * #O) := by
    by_cases hMP0 : #fx = 0
    ·
      have hQ2_0 : #Q2 = 0 := by omega
      have hMAP_le_O : #fk ≤ #O := by
        rcases dh fk
            (fun E hE => (𝒞.1 (𝒝.1 hE).1).2) qg with
          wo | ⟨w, hw⟩
        · omega
        ·
          let lp := A.filter fun z => z.val % 2 = (w.val + M) % 2
          have xu : #lp ≤ #O := by
            rcases 𝓬 (w.val + M) with h0 | h1
            · have : lp = E := by ext z; simp [lp, E, h0]
              rw [this]; exact hle_eo
            · have : lp = O := by ext z; simp [lp, O, h1]
              rw [this]
          have be : fk ⊆ lp.image (fun z => ({w, z} : Fs (Zm (2 * M)))) := by
            intro E0 hE0
            rcases 𝒝.1 hE0 with ⟨hE0_2, y, _, _, heq⟩
            obtain ⟨z, hzw, qh⟩ := ac
              (𝒞.1 hE0_2).2 (hw E0 hE0)
            have hzA : z ∈ A := (𝒞.1 hE0_2).1 (by rw [qh]; simp)
            rw [qh, 𝒪 hzw.symm] at heq
            have zj : z.val % 2 = (w.val + M) % 2 := by
              have h0 := df hM y
              rw [heq, ax hM] at h0
              have h1 := ax hM w z
              have yh : (M : Zm (2 * M)).val = M := by
                rw [𝕟, 𝔊 (by omega)]
              rw [yh] at h0; omega
            exact 𝒡.2 ⟨z, 𝒝.2 ⟨hzA, zj⟩, qh.symm⟩
          calc #fk ≤ #(lp.image fun z => ({w, z} : Fs _)) := 𝒱 be
            _ ≤ #lp := 𝓶
            _ ≤ #O := xu
      have : #Q_M ≤ 2 + 4 * #O := by omega
      exact le_trans this (le_max_right _ _)
    ·
      obtain ⟨PQ, hPQ⟩ := 𝒧.1 (by omega : 0 < #fx)
      rcases 𝒝.1 hPQ with ⟨gx, hdjPQ, hsumPQ⟩
      rcases 𝓋.1 gx with ⟨hP2, hQ2'⟩
      have rt : ∀ E0 ∈ fk, ¬ Disjoint E0 PQ.1 /\ ¬ Disjoint E0 PQ.2 := by
        intro E0 hE0
        rcases 𝒝.1 hE0 with ⟨hE0_2, y, hyA, _, heq⟩
        constructor
        · intro hdj
          have hU4 : E0 ∪ PQ.1 ∈ A.powersetCard 4 := by
            rw [𝒞]
            exact ⟨𝒽 (𝒞.1 hE0_2).1 (𝒞.1 hP2).1,
              by rw [𝒰 hdj, (𝒞.1 hE0_2).2,
                (𝒞.1 hP2).2]⟩
          apply cn hv hyA hQ2' hU4
          rw [𝓡 hdj]
          linear_combination heq + hsumPQ + aw (M := M)
        · intro hdj
          have hU4 : E0 ∪ PQ.2 ∈ A.powersetCard 4 := by
            rw [𝒞]
            exact ⟨𝒽 (𝒞.1 hE0_2).1 (𝒞.1 hQ2').1,
              by rw [𝒰 hdj, (𝒞.1 hE0_2).2,
                (𝒞.1 hQ2').2]⟩
          apply cn hv hyA hP2 hU4
          rw [𝓡 hdj]
          linear_combination heq - hsumPQ
      have hMAP_le2 : #fk ≤ 2 :=
        gb fk PQ.1 PQ.2
          (𝒞.1 hP2).2 (𝒞.1 hQ2').2 hdjPQ
          (fun E hE => (𝒞.1 (𝒝.1 hE).1).2)
          rt qg
      have : #Q_M ≤ 18 := by omega
      exact le_trans this (le_max_left _ _)
  have hT2_le : #T2 ≤ max 9 (2 * #O + 1) := by
    have : 2 * #T2 ≤ max 18 (2 + 4 * #O) := le_trans ru hQM_le
    rcases le_total 18 (2 + 4 * #O) with h | h
    · rw [max_eq_right h] at this
      have : #T2 ≤ 2 * #O + 1 := by omega
      exact le_trans this (le_max_right _ _)
    · rw [max_eq_left h] at this
      have : #T2 ≤ 9 := by omega
      exact le_trans this (le_max_left _ _)
  have hU_ge_odd : 2 * #A - 5 ≤ #cd := by
    have hnb := ga #E #O (by exact he2) (by exact hle_eo) (by omega)
    rw [aar] at hnb
    omega
  have aad : Even #cd := by
    apply ce
    rintro ⟨a, b⟩ hp
    rcases 𝒝.1 hp with ⟨hpO, hUa⟩
    rcases 𝒨.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨𝒝.2 ⟨𝒨.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
    · rintro ⟨u, hu, v, hvA, heq⟩
      exact hUa ⟨v, hvA, u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
    · intro h; exact hne (Prod.mk.inj h).1.symm
  rcases aad with ⟨k, hk⟩
  change #cd = k + k at hk
  change 2 * #A - 4 ≤ #cd
  omega
end BalancedUEdges
end OMA.MinModulusEvenH1
open Finset Arxiv.«2607.08366» OMA.MinModulusEvenH1 in
theorem ca : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H1 := by
  intro N hN92 hN124 hNev A hA7 au he2 ho2 hv
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
  have hM : 0 < M := by omega
  have hU := OMA.MinModulusEvenH1.balanced_U_ord_lower_bound hM hv au (by omega) he2 ho2
  have h3A := OMA.MinModulusEvenH1.card_sum3_bound hv au
  have h4A := OMA.MinModulusEvenH1.card_sum4_bound hv au (by omega)
  have h1 := OMA.MinModulusEvenH1.self_multiset_repr A
  have h2 := OMA.MinModulusEvenH1.add_multiset_repr h1 h1
  have h3 := OMA.MinModulusEvenH1.add_multiset_repr h2 h1
  have h4 := OMA.MinModulusEvenH1.add_multiset_repr h3 h1
  have hc := OMA.MinModulusEvenH1.complement_inter_le (by omega) hv (by omega : 3 + 4 = #A) h3 h4
  rw [hA7] at hU h3A h4A hc
  norm_num [𝓑] at hU h3A h4A hc
  omega
open Finset Arxiv.«2607.08366» OMA.MinModulusEvenH1 in
theorem bz : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H2 := by
  intro N hN184 hN248 hNev A hA8 au he2 ho2 hv
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
  have hM : 0 < M := by omega
  have hU := OMA.MinModulusEvenH1.balanced_U_ord_lower_bound hM hv au (by omega) he2 ho2
  have h4A := OMA.MinModulusEvenH1.card_sum4_bound hv au (by omega)
  have h1 := OMA.MinModulusEvenH1.self_multiset_repr A
  have h2 := OMA.MinModulusEvenH1.add_multiset_repr h1 h1
  have h3 := OMA.MinModulusEvenH1.add_multiset_repr h2 h1
  have h4 := OMA.MinModulusEvenH1.add_multiset_repr h3 h1
  have hc := OMA.MinModulusEvenH1.complement_inter_le (by omega) hv (by omega : 4 + 4 = #A) h4 h4
  rw [hA8] at hU h4A hc
  norm_num [𝓑] at hU h4A hc
  omega
open OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1
namespace OMA.Proof_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1_H3
open Finset Arxiv.«2607.08366»
def dot : List ℕ -> List ℕ -> ℕ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0
def qm : List ℕ -> ℕ
  | [] => 0
  | a :: l => a + qm l
def hit (N s : ℕ) (l : List ℕ) : List (List ℕ) -> Bool
  | [] => false
  | m :: W => match Nat.beq (dot m l % N) s with
    | true => true
    | false => hit N s l W
def mc (N : ℕ) (W : List (List ℕ)) (l : List ℕ) : Bool := hit N (qm l % N) l W
def leq : List ℕ -> List ℕ -> Bool
  | [], [] => true
  | a :: l, b :: m => match Nat.beq a b with
    | true => leq l m
    | false => false
  | _, _ => false
def sw (l : List ℕ) : List (List ℕ) -> Bool
  | [] => false
  | m :: L => match leq l m with
    | true => true
    | false => sw l L
def ng (k : ℕ) (W : List (List ℕ)) : Prop :=
  ∀ m ∈ W, m.length = k /\ qm m = k /\ m ≠ 𝕦 k 1
instance (k : ℕ) (W : List (List ℕ)) : Decidable (ng k W) := by
  unfold ng; infer_instance
theorem oi : ∀ l : List ℕ, qm l = l.sum
  | [] => rfl
  | a :: l => by simp [qm, oi l]
theorem uz : ∀ l m : List ℕ, leq l m = true -> l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
  | a :: l, b :: m, h => by
    simp only [leq] at h
    split at h
    · next hab => rw [𝕑 hab, uz l m h]
    · exact absurd h (by simp)
theorem ma (l : List ℕ) : ∀ L : List (List ℕ), sw l L = true -> l ∈ L
  | [], h => by simp [sw] at h
  | m :: L, h => by
    simp only [sw] at h
    split at h
    · next hm => rw [uz l m hm]; exact 𝕚
    · exact 𝕒 _ (ma l L h)
theorem nt (N s : ℕ) (l : List ℕ) :
    ∀ W : List (List ℕ), hit N s l W = true -> ∃ m ∈ W, dot m l % N = s
  | [], h => by simp [hit] at h
  | m :: W, h => by
    simp only [hit] at h
    split at h
    · next hm => exact ⟨m, 𝕚, 𝕑 hm⟩
    · obtain ⟨m', hm', e⟩ := nt N s l W h
      exact ⟨m', 𝕒 _ hm', e⟩
def lk {N : ℕ} : List (Zm N) -> List ℕ -> Zm N -> ℕ
  | x :: L, k :: m, y => if y = x then k else lk L m y
  | _, _, _ => 0
theorem uw {N : ℕ} : ∀ (L : List (Zm N)) (m : List ℕ), L.Nodup -> m.length = L.length ->
    L.map (lk L m) = m
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: L, k :: m, hnd, h => by
    rw [𝕣] at hnd
    have ih := uw L m hnd.2 (by simpa using h)
    have h1 : lk (x :: L) (k :: m) x = k := by simp [lk]
    have h2 : L.map (lk (x :: L) (k :: m)) = L.map (lk L m) := 𝖜 (fun y hy => by
        simp only [lk]
        rw [if_neg (by rintro rfl; exact hnd.1 hy)])
    rw [𝔫, h1, h2, ih]
theorem lj {N : ℕ} (g : Zm N -> ℕ) : ∀ l : List ℕ,
    ((l.map (𝓩 : ℕ -> Zm N)).map (fun a => (g a : Zm N) * a)).sum =
      ((dot ((l.map (𝓩 : ℕ -> Zm N)).map g) l : ℕ) : Zm N)
  | [] => by simp [dot]
  | x :: l => by
    simp only [𝔫, 𝖖, dot, 𝕌, 𝕊]
    rw [lj g l]
theorem sv {N : ℕ} (l m : List ℕ) (na : (l.map (𝓩 : ℕ -> Zm N)).Nodup)
    (zm : m.length = l.length) (bk : qm m = l.length) (hne : m ≠ 𝕦 l.length 1)
    (hdot : dot m l % N = qm l % N) :
    ¬ IsValidMod ((l.map (𝓩 : ℕ -> Zm N)).toFinset) := by
  intro hv
  set L := l.map (𝓩 : ℕ -> Zm N) with hL
  have yi : L.length = l.length := by simp [hL]
  have qz : L.map (lk L m) = m := uw L m na (by rw [zm, yi])
  have dp : #(L.toFinset) = l.length := by rw [𝖕 na, yi]
  have h1 : ∑ a ∈ L.toFinset, lk L m a = #(L.toFinset) := by
    rw [𝔯 _ na, qz, dp, ← oi, bk]
  have h2 : ∑ a ∈ L.toFinset, ((lk L m a : ℕ) : Zm N) * a = ∑ a ∈ L.toFinset, a := by
    rw [𝔯 _ na, 𝔯 _ na, hL, lj, ← hL, qz, 𝖛, hL, ← Nat.cast_list_sum, ← oi]
    exact (𝔸 _ _ _).mpr hdot
  have h3 := hv (lk L m) h1 h2
  apply hne
  rw [← qz, 𝖞]
  refine ⟨by simp [yi], fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := 𝓷.mp hb
  exact h3 a (𝓣.mpr ha)
theorem cl {N k : ℕ} {W : List (List ℕ)} (hW : ng k W) (l : List ℕ)
    (na : (l.map (𝓩 : ℕ -> Zm N)).Nodup) (hk : l.length = k) (h : mc N W l = true) :
    ¬ IsValidMod ((l.map (𝓩 : ℕ -> Zm N)).toFinset) := by
  obtain ⟨m, hm, hdot⟩ := nt N _ l W h
  obtain ⟨h1, h2, h3⟩ := hW m hm
  subst hk
  exact sv l m na h1 h2 h3 hdot
theorem fq {α : Type*} [DecidableEq α] (L : List α) (h : #L.toFinset = L.length) :
    L.Nodup := by
  rw [ā] at h
  exact Ā.mp ((𝖟 L).eq_of_length h)
def W4 : List (List ℕ) :=
  [[0,1,0,3],
  [1,0,3,0],
  [0,0,2,2],
  [0,3,0,1],
  [3,0,1,0],
  [0,2,2,0],
  [0,0,0,4],
  [0,0,4,0],
  [0,4,0,0],
  [4,0,0,0],
  [0,0,1,3],
  [0,0,3,1],
  [1,3,0,0],
  [3,1,0,0],
  [0,1,3,0],
  [0,3,1,0],
  [1,0,0,3],
  [3,0,0,1]]
def W5 : List (List ℕ) :=
  [[1,1,0,3,0],
  [0,0,2,1,2],
  [0,2,1,2,0],
  [1,0,2,2,0],
  [3,0,1,1,0],
  [0,1,0,2,2],
  [0,1,1,0,3],
  [1,0,1,3,0],
  [0,0,1,2,2],
  [3,1,0,1,0],
  [0,1,2,2,0],
  [0,2,2,1,0],
  [1,0,0,2,2],
  [2,0,0,3,0],
  [3,0,0,2,0],
  [0,2,0,3,0],
  [3,0,2,0,0],
  [1,0,3,1,0],
  [0,0,3,0,2],
  [0,1,3,1,0],
  [2,0,3,0,0],
  [0,3,0,0,2],
  [1,3,0,1,0],
  [0,1,0,1,3],
  [1,0,1,0,3],
  [1,3,1,0,0],
  [0,3,0,2,0],
  [1,0,0,1,3],
  [0,0,2,0,3],
  [0,2,0,0,3],
  [0,0,0,3,2],
  [0,2,3,0,0],
  [0,3,2,0,0],
  [1,1,3,0,0],
  [0,3,1,1,0],
  [0,0,0,2,3],
  [3,1,1,0,0],
  [3,0,0,0,2],
  [0,1,1,3,0],
  [0,0,1,1,3],
  [1,1,0,0,3],
  [2,0,0,0,3],
  [0,0,3,2,0],
  [2,3,0,0,0],
  [0,0,2,3,0],
  [3,2,0,0,0],
  [0,0,0,0,5],
  [0,0,0,5,0],
  [0,0,5,0,0],
  [0,5,0,0,0],
  [0,0,0,1,4],
  [0,0,1,0,4],
  [0,0,1,4,0],
  [0,0,4,1,0],
  [0,1,0,0,4],
  [0,1,0,4,0],
  [0,1,4,0,0],
  [0,4,0,1,0],
  [0,4,1,0,0],
  [1,0,0,0,4],
  [1,0,0,4,0],
  [1,0,4,0,0],
  [1,4,0,0,0],
  [4,0,0,1,0],
  [4,0,1,0,0],
  [4,1,0,0,0],
  [5,0,0,0,0]]
def W6 : List (List ℕ) :=
  [[0,0,1,1,3,1],
  [0,0,1,3,1,1],
  [0,0,1,0,2,3],
  [0,0,3,2,0,1],
  [0,0,1,0,3,2],
  [0,0,2,3,0,1],
  [0,0,0,3,2,1],
  [0,0,1,2,3,0],
  [0,0,2,1,0,3],
  [0,0,3,0,1,2],
  [0,0,0,3,0,3],
  [0,0,3,0,0,3],
  [0,0,3,0,3,0],
  [0,0,1,1,1,3],
  [0,0,3,1,1,1],
  [0,0,0,3,3,0],
  [0,0,0,1,2,3],
  [0,0,1,2,0,3],
  [0,0,3,0,2,1],
  [0,0,3,2,1,0],
  [0,0,0,1,3,2],
  [0,0,2,3,1,0],
  [0,0,0,3,1,2],
  [0,0,2,1,3,0],
  [0,0,0,1,0,5],
  [0,0,5,0,1,0],
  [0,0,0,0,3,3],
  [0,0,3,3,0,0],
  [0,0,0,2,1,3],
  [0,0,3,1,2,0],
  [0,0,0,2,3,1],
  [0,0,1,3,0,2],
  [0,0,1,3,2,0],
  [0,0,2,0,3,1],
  [0,0,1,1,0,4],
  [0,0,4,0,1,1],
  [0,0,0,1,5,0],
  [0,0,0,1,1,4],
  [0,0,0,4,1,1],
  [0,0,1,0,1,4],
  [0,0,1,0,4,1],
  [0,0,1,1,4,0],
  [0,0,1,4,0,1],
  [0,0,4,1,0,1]]
def W7 : List (List ℕ) :=
  [[0,0,3,1,1,1,1],
  [0,3,0,1,1,1,1],
  [0,0,0,3,0,0,4],
  [0,0,0,4,0,0,3],
  [0,1,4,0,1,1,0],
  [0,4,1,0,1,1,0],
  [0,2,3,0,1,1,0],
  [0,3,2,0,1,1,0],
  [0,1,1,0,1,4,0],
  [0,1,1,0,4,1,0],
  [0,0,2,0,1,1,3],
  [0,0,2,3,1,1,0],
  [0,2,0,0,1,1,3],
  [0,2,0,3,1,1,0],
  [0,0,0,0,0,0,7],
  [0,0,0,7,0,0,0],
  [0,0,4,0,0,0,3],
  [0,0,4,0,0,3,0],
  [0,0,4,0,3,0,0],
  [0,0,4,3,0,0,0],
  [0,2,2,0,0,0,3],
  [0,2,2,0,0,3,0],
  [0,2,2,0,3,0,0],
  [0,2,2,3,0,0,0],
  [0,0,2,1,1,0,3],
  [0,0,2,3,0,1,1],
  [0,2,0,1,1,0,3],
  [0,2,0,3,0,1,1],
  [0,0,0,0,0,4,3],
  [0,0,0,0,0,7,0],
  [0,0,0,0,7,0,0],
  [0,0,0,3,4,0,0],
  [0,0,2,1,0,1,3],
  [0,0,2,3,1,0,1],
  [0,2,0,1,0,1,3],
  [0,2,0,3,1,0,1],
  [0,0,0,0,0,3,4],
  [0,0,0,0,3,0,4],
  [0,0,0,4,0,3,0],
  [0,0,0,4,3,0,0]]
def L5_0 : List (List ℕ) :=
  [[0,1,3,7,15],
  [0,1,3,15,25],
  [0,1,4,6,16],
  [0,1,4,16,24],
  [0,1,6,16,28],
  [0,1,7,15,27],
  [0,1,9,13,15],
  [0,1,9,15,19],
  [0,1,10,12,16],
  [0,1,10,16,18],
  [0,1,12,16,22],
  [0,1,13,15,21],
  [0,1,15,19,21],
  [0,1,15,25,27],
  [0,1,16,18,22],
  [0,1,16,24,28],
  [0,2,3,8,18],
  [0,2,3,18,26],
  [0,2,5,6,20],
  [0,2,5,20,24],
  [0,2,6,14,15],
  [0,2,6,14,17],
  [0,2,6,14,21],
  [0,2,6,14,29],
  [0,2,6,15,20],
  [0,2,6,17,20],
  [0,2,6,20,21],
  [0,2,8,12,15],
  [0,2,8,12,17],
  [0,2,8,12,23],
  [0,2,8,12,27],
  [0,2,8,15,18],
  [0,2,8,17,18],
  [0,2,8,18,23],
  [0,2,9,14,24],
  [0,2,9,20,24],
  [0,2,11,12,26],
  [0,2,11,18,26],
  [0,2,12,15,26],
  [0,2,12,17,26],
  [0,2,12,26,27],
  [0,2,14,15,24],
  [0,2,14,17,24],
  [0,2,14,24,29],
  [0,2,15,18,26],
  [0,2,15,20,24],
  [0,2,17,18,26],
  [0,2,17,20,24],
  [0,3,4,10,18],
  [0,3,4,18,28]]
def L5_1 : List (List ℕ) :=
  [[0,3,5,11,15],
  [0,3,5,15,29],
  [0,3,7,13,15],
  [0,3,8,14,18],
  [0,3,10,16,18],
  [0,3,11,15,17],
  [0,3,13,15,19],
  [0,3,14,18,20],
  [0,3,15,17,23],
  [0,3,15,19,25],
  [0,3,15,23,29],
  [0,3,16,18,22],
  [0,3,18,20,26],
  [0,3,18,22,28],
  [0,4,6,7,22],
  [0,4,6,15,16],
  [0,4,6,15,22],
  [0,4,6,16,19],
  [0,4,6,16,21],
  [0,4,6,19,22],
  [0,4,6,21,22],
  [0,4,7,22,24],
  [0,4,9,16,24],
  [0,4,9,22,24],
  [0,4,10,12,15],
  [0,4,10,12,19],
  [0,4,10,12,25],
  [0,4,10,12,27],
  [0,4,10,15,18],
  [0,4,10,18,19],
  [0,4,10,18,25],
  [0,4,12,13,28],
  [0,4,12,15,28],
  [0,4,12,19,28],
  [0,4,12,27,28],
  [0,4,13,18,28],
  [0,4,15,16,24],
  [0,4,15,18,28],
  [0,4,15,22,24],
  [0,4,16,19,24],
  [0,4,18,19,28],
  [0,4,19,22,24],
  [0,5,6,8,20],
  [0,5,8,20,24],
  [0,5,9,15,17],
  [0,5,9,15,23],
  [0,5,11,15,27],
  [0,5,12,14,20],
  [0,5,12,20,26],
  [0,5,14,18,20]]
def L5_2 : List (List ℕ) :=
  [[0,5,15,17,21],
  [0,5,15,21,23],
  [0,5,15,27,29],
  [0,5,18,20,26],
  [0,6,7,10,22],
  [0,6,8,11,26],
  [0,6,8,15,20],
  [0,6,8,15,26],
  [0,6,8,20,21],
  [0,6,8,20,23],
  [0,6,8,21,26],
  [0,6,8,23,26],
  [0,6,10,13,28],
  [0,6,10,15,22],
  [0,6,10,15,28],
  [0,6,10,21,22],
  [0,6,10,21,28],
  [0,6,10,22,25],
  [0,6,10,25,28],
  [0,6,11,14,26],
  [0,6,13,16,28],
  [0,6,14,15,26],
  [0,6,14,21,26],
  [0,6,14,26,29],
  [0,6,15,16,28],
  [0,6,16,21,28],
  [0,7,9,15,19],
  [0,7,9,15,25],
  [0,7,10,22,24],
  [0,7,12,16,22],
  [0,7,12,22,28],
  [0,7,13,15,27],
  [0,7,15,19,21],
  [0,7,15,21,25],
  [0,7,16,18,22],
  [0,7,18,22,28],
  [0,8,9,20,24],
  [0,8,9,24,26],
  [0,8,11,24,26],
  [0,8,12,14,15],
  [0,8,12,14,23],
  [0,8,12,14,27],
  [0,8,12,14,29],
  [0,8,14,15,18],
  [0,8,14,18,23],
  [0,8,14,18,29],
  [0,8,15,20,24],
  [0,8,15,24,26],
  [0,8,20,23,24],
  [0,8,23,24,26]]
def L5_3 : List (List ℕ) :=
  [[0,9,10,22,24],
  [0,9,10,24,28],
  [0,9,11,15,23],
  [0,9,11,15,29],
  [0,9,13,15,25],
  [0,9,14,24,26],
  [0,9,15,17,29],
  [0,9,16,24,28],
  [0,10,12,15,16],
  [0,10,12,16,25],
  [0,10,12,16,27],
  [0,10,13,24,28],
  [0,10,15,16,18],
  [0,10,15,22,24],
  [0,10,15,24,28],
  [0,10,16,18,25],
  [0,10,22,24,25],
  [0,10,24,25,28],
  [0,11,12,20,26],
  [0,11,14,24,26],
  [0,11,15,17,27],
  [0,11,15,21,23],
  [0,11,15,21,29],
  [0,11,18,20,26],
  [0,12,13,22,28],
  [0,12,14,15,20],
  [0,12,14,20,27],
  [0,12,14,20,29],
  [0,12,15,16,22],
  [0,12,15,20,26],
  [0,12,15,22,28],
  [0,12,16,22,27],
  [0,12,20,26,27],
  [0,12,22,27,28],
  [0,13,15,19,27],
  [0,13,15,21,25],
  [0,13,16,24,28],
  [0,13,18,22,28],
  [0,14,15,18,20],
  [0,14,15,24,26],
  [0,14,18,20,29],
  [0,14,24,26,29],
  [0,15,16,18,22],
  [0,15,16,24,28],
  [0,15,17,21,29],
  [0,15,17,23,27],
  [0,15,18,20,26],
  [0,15,18,22,28],
  [0,15,19,25,27],
  [0,15,23,27,29]]
def L5 : List (List ℕ) := L5_0 ++ L5_1 ++ L5_2 ++ L5_3
def L6_0 : List (List ℕ) :=
  [[30,0,1,16,24,28],
  [30,0,1,46,54,58],
  [30,0,31,16,24,28],
  [30,0,31,46,54,58],
  [30,0,2,6,14,29],
  [30,0,2,6,14,59],
  [30,0,32,36,44,29],
  [30,0,32,36,44,59],
  [30,0,2,17,18,26],
  [30,0,2,47,18,26],
  [30,0,32,17,48,56],
  [30,0,32,47,48,56],
  [30,0,4,36,19,52],
  [30,0,4,36,49,52],
  [30,0,34,6,19,22],
  [30,0,34,6,49,22]]
def L6_1 : List (List ℕ) :=
  [[30,0,4,12,13,28],
  [30,0,4,12,43,28],
  [30,0,34,42,13,58],
  [30,0,34,42,43,58],
  [30,0,7,16,48,52],
  [30,0,7,46,18,22],
  [30,0,37,16,48,52],
  [30,0,37,46,18,22],
  [30,0,8,11,24,56],
  [30,0,8,41,24,56],
  [30,0,38,11,54,26],
  [30,0,38,41,54,26],
  [30,0,8,12,44,23],
  [30,0,8,12,44,53],
  [30,0,38,42,14,23],
  [30,0,38,42,14,53]]
def L6 : List (List ℕ) := L6_0 ++ L6_1
def ok5 (a b c d : ℕ) : Bool :=
  match mc 30 W5 [0, a, b, c, d] with
  | true => true
  | false => sw [0, a, b, c, d] L5
def ok4 (a b c : ℕ) : Bool :=
  match mc 30 W4 [0, a, b, c] with
  | true => true
  | false => (𝕏 (c + 1) (29 - c)).all fun d => ok5 a b c d
def ec (a : ℕ) : Bool :=
  (𝕏 (a + 1) (29 - a)).all fun b => (𝕏 (b + 1) (29 - b)).all fun c => ok4 a b c
set_option maxRecDepth 100000 in
theorem kA1 : ec 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA2 : ec 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA3 : ec 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA4 : ec 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA5 : ec 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA6 : ec 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA7 : ec 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA8 : ec 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA9 : ec 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA10 : ec 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA11 : ec 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA12 : ec 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA13 : ec 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA14 : ec 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA15 : ec 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA16 : ec 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA17 : ec 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA18 : ec 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA19 : ec 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA20 : ec 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA21 : ec 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA22 : ec 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA23 : ec 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA24 : ec 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA25 : ec 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem kA26 : ec 26 = true := by decide +kernel
theorem yo (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 26) : ec a = true := by
  interval_cases a <;> simp only [kA1, kA2, kA3, kA4, kA5, kA6, kA7, kA8, kA9, kA10, kA11, kA12, kA13, kA14, kA15, kA16, kA17, kA18, kA19, kA20, kA21, kA22, kA23, kA24, kA25, kA26]
theorem w4 : ng 4 W4 := by decide +kernel
theorem w5 : ng 5 W5 := by decide +kernel
theorem w6 : ng 6 W6 := by decide +kernel
theorem w7 : ng 7 W7 := by decide +kernel
theorem us {N : ℕ} [NeZero N] (C : Fs (Zm N)) :
    C = (((C.image 𝕱).sort (· ≤ ·)).map (𝓩 : ℕ -> Zm N)).toFinset := by
  ext y
  simp only [𝓣, 𝓷, 𝔳, 𝒡]
  constructor
  · intro hy
    exact ⟨y.val, ⟨y, hy, rfl⟩, 𝓘 y⟩
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    rwa [𝓘]
theorem eq5 : ∀ s : List ℕ, s.length = 5 -> ∃ x0 a b c d, s = [x0, a, b, c, d]
  | [x0, a, b, c, d], _ => ⟨x0, a, b, c, d, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h
theorem acf (C : Fs (Zm 30)) (hC : #C = 5) (h0 : (0 : Zm 30) ∈ C)
    (hv : IsValidMod C) : ∃ l ∈ L5, C = (l.map (𝓩 : ℕ -> Zm 30)).toFinset := by
  have hCs := us C
  set s := (C.image 𝕱).sort (· ≤ ·) with hs
  have zm : s.length = 5 := by
    rw [hs, 𝕾, 𝒩 _ (𝓠 30), hC]
  have hpw : s.Pairwise (· ≤ ·) := 𝕼 _ _
  have hnd : s.Nodup := 𝕸 _ _
  have hlt : ∀ x ∈ s, x < 30 := by
    intro x hx
    rw [hs, 𝔳, 𝒡] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact 𝔋 c
  have h0s : 0 ∈ s := by
    rw [hs, 𝔳, 𝒡]
    exact ⟨0, h0, 𝕧⟩
  have na : (s.map (𝓩 : ℕ -> Zm 30)).Nodup := by
    apply fq
    rw [← hCs, hC, 𝔷, zm]
  obtain ⟨x0, a, b, c, d, hsd⟩ := eq5 s zm
  rw [hsd] at hpw hnd hlt h0s hCs na
  simp only [𝖗, 𝔕, 𝔈, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  simp only [𝕣, 𝔕, 𝔈, or_false, not_or, 𝖘, and_true] at hnd
  simp only [𝔕, 𝔈, or_false, forall_eq_or_imp, forall_eq] at hlt
  simp only [𝔕, 𝔈, or_false] at h0s
  have hx0 : x0 = 0 := by omega
  subst hx0
  have hA := yo a (by omega) (by omega)
  simp only [ec, 𝔛, 𝕞] at hA
  have h4 := hA b (by omega) c (by omega)
  unfold ok4 at h4
  split at h4
  · next hk =>
    exfalso
    refine cl w4 [0, a, b, c] ?_ rfl hk (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.isValidMod_subset ?_ hv)
    · exact (𝕳 (by simp) na)
    · rw [hCs]
      intro y hy
      simp only [𝓣, 𝓷, 𝔕, 𝔈,
        or_false] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, by tauto, rfl⟩
  · simp only [𝔛, 𝕞] at h4
    have h5 := h4 d (by omega)
    unfold ok5 at h5
    split at h5
    · next hk =>
      exact absurd (hCs ▸ hv) (cl w5 _ na rfl hk)
    · exact ⟨_, ma _ _ h5, hCs⟩
def jp (M : ℕ) (l : List ℕ) (bs : List Bool) : List ℕ := 𝕫 (fun x b => x + if b then M else 0) l bs
theorem fz {α β γ : Type*} (F : α -> β -> γ) (g : α -> β) :
    ∀ l : List α, 𝕫 F l (l.map g) = l.map fun x => F x (g x)
  | [] => rfl
  | x :: l => by simp [fz F g l]
theorem nn (M : ℕ) [NeZero M] (E : Fs (Zm (2 * M)))
    (inj : 𝒼 (𝓼 (dvd_mul_left M 2) (Zm M)) E) (l : List ℕ)
    (zp : E.image (𝓼 (dvd_mul_left M 2) (Zm M)) =
      (l.map (𝓩 : ℕ -> Zm M)).toFinset) :
    ∃ bs : List Bool, bs.length = l.length /\
      E = ((jp M l bs).map (𝓩 : ℕ -> Zm (2 * M))).toFinset := by
  classical
  have hM : 0 < M := 𝔮 (NeZero.ne M)
  set f := 𝓼 (dvd_mul_left M 2) (Zm M) with hf
  refine ⟨l.map fun x => decide (((x : ℕ) : Zm (2 * M)) ∉ E), by simp, ?_⟩
  rw [jp, fz]
  have key : ∀ (y : Zm (2 * M)) (x : ℕ), f y = (x : Zm M) ->
      y = (x : Zm (2 * M)) \/ y = ((x + M : ℕ) : Zm (2 * M)) := by
    intro y x h
    have h' : 𝓼 (show M ∣ 2 * M by exact dvd_mul_left _ _) (Zm M)
        (y - (x : Zm (2 * M))) = 0 := by
      rw [map_sub, map_natCast]
      exact sub_eq_zero.mpr h
    rcases OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.project_kernel M hM (y - x) h' with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · right
      push_cast
      linear_combination e
  have hMne : ((M : ℕ) : Zm (2 * M)) ≠ 0 := by
    rw [Ne, 𝓦]
    intro hd
    have := 𝕩 hM hd
    omega
  ext y
  simp only [𝓣, 𝓷]
  constructor
  · intro hy
    have hfy : f y ∈ (l.map (𝓩 : ℕ -> Zm M)).toFinset :=
      zp ▸ 𝓀 f hy
    simp only [𝓣, 𝓷] at hfy
    obtain ⟨x, hx, hxy⟩ := hfy
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rcases key y x hxy.symm with e | e
    · have hxE : ((x : ℕ) : Zm (2 * M)) ∈ E := e ▸ hy
      simp [hxE, e]
    · by_cases hxE : ((x : ℕ) : Zm (2 * M)) ∈ E
      · exfalso
        have hxy' : ((x : ℕ) : Zm (2 * M)) = y :=
          inj (𝒿.mpr hxE) (𝒿.mpr hy) (by rw [map_natCast, hxy])
        apply hMne
        rw [e] at hxy'
        push_cast at hxy'
        linear_combination -hxy'
      · simp [hxE, e]
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    by_cases hxE : ((x : ℕ) : Zm (2 * M)) ∈ E
    · simp [hxE]
    · have hx' : (x : Zm M) ∈ E.image f := by
        rw [zp]
        simp only [𝓣, 𝓷]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hfy⟩ := 𝒡.mp hx'
      rcases key y x hfy with e | e
      · exact absurd (e ▸ hy) hxE
      · simp only [hxE, not_false_eq_true, decide_true, if_true]
        exact e ▸ hy
def fp : ℕ -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (fp n).flatMap fun bs => [false :: bs, true :: bs]
theorem ib : ∀ bs : List Bool, bs ∈ fp bs.length
  | [] => by simp [fp]
  | b :: bs => by
    simp only [fp, 𝖝, 𝖙]
    exact ⟨bs, ib bs, by cases b <;> simp⟩
def ok6 (l : List ℕ) : Bool :=
  match decide l.Nodup with
  | false => true
  | true => match mc 60 W6 l with
    | true => true
    | false => sw l L6
def um (L : List (List ℕ)) : Bool :=
  L.all fun lC => (fp 5).all fun bs => ok6 (30 :: jp 30 lC bs)
set_option maxRecDepth 100000 in
theorem k2_0 : um L5_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem k2_1 : um L5_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem k2_2 : um L5_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem k2_3 : um L5_3 = true := by decide +kernel
theorem yr (lC : List ℕ) (hlC : lC ∈ L5) (bs : List Bool) (hbs : bs ∈ fp 5) :
    ok6 (30 :: jp 30 lC bs) = true := by
  have key : ∀ L, um L = true -> lC ∈ L -> ok6 (30 :: jp 30 lC bs) = true := by
    intro L h hm
    simp only [um, 𝔛] at h
    exact h lC hm bs hbs
  unfold L5 at hlC
  simp only [𝕤] at hlC
  rcases hlC with ((h | h) | h) | h
  · exact key _ k2_0 h
  · exact key _ k2_1 h
  · exact key _ k2_2 h
  · exact key _ k2_3 h
def ok7 (l : List ℕ) : Bool :=
  match decide l.Nodup with
  | false => true
  | true => mc 120 W7 l
def aay (L : List (List ℕ)) : Bool :=
  L.all fun lB => lB.all fun x => (fp 6).all fun bs =>
    ok7 (60 :: jp 60 (lB.map fun z => (z + 60 - x) % 60) bs)
set_option maxRecDepth 100000 in
theorem k3_0 : aay L6_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem k3_1 : aay L6_1 = true := by decide +kernel
theorem yp (lB : List ℕ) (hlB : lB ∈ L6) (x : ℕ) (hx : x ∈ lB) (bs : List Bool)
    (hbs : bs ∈ fp 6) :
    ok7 (60 :: jp 60 (lB.map fun z => (z + 60 - x) % 60) bs) = true := by
  have key : ∀ L, aay L = true -> lB ∈ L ->
      ok7 (60 :: jp 60 (lB.map fun z => (z + 60 - x) % 60) bs) = true := by
    intro L h hm
    simp only [aay, 𝔛] at h
    exact h lB hm x hx bs hbs
  unfold L6 at hlB
  simp only [𝕤] at hlB
  rcases hlB with h | h
  · exact key _ k3_0 h
  · exact key _ k3_1 h
theorem ut : ∀ l ∈ L5, l.length = 5 := by decide +kernel
theorem acd : ∀ l ∈ L6, l.length = 6 /\ ∀ x ∈ l, x < 60 := by decide +kernel
theorem nf (y z : ℕ) (hy : y < 60) :
    (((z + 60 - y) % 60 : ℕ) : Zm 60) = (z : Zm 60) - (y : Zm 60) := by
  rw [𝖓, Nat.cast_sub (by omega), 𝕌]
  have : ((60 : ℕ) : Zm 60) = 0 := 𝕛 60
  rw [this, add_zero]
theorem core (A : Fs (Zm (2 * 60))) (hA : #A = 7) (h0 : (0 : Zm (2 * 60)) ∈ A)
    (h60 : ((60 : ℕ) : Zm (2 * 60)) ∈ A) (hv : IsValidMod A) : False := by
  classical
  obtain ⟨B, hBc, hBdef, fl, hvB⟩ := OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.merge_pair 60 (by norm_num) A h0 h60 hv
  have hB6 : #B = 6 := by rw [hBc, hA]
  have hf60 : (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halfMap 60) = 𝓼 (dvd_mul_left 60 2) (Zm 60) := rfl
  rw [hf60] at hBdef fl
  have h0B : (0 : Zm 60) ∈ B := by
    rw [hBdef]
    exact 𝒡.mpr ⟨0, 𝒜.mpr ⟨by decide, h0⟩, map_zero _⟩
  have abm : ¬ 𝒼 (fun x => 2 * x) (B : Set (Zm 60)) := fun inj => by
    have := (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.T7_6 (N := 60) (by norm_num) hvB hB6).2 inj
    omega
  simp only [𝒼, not_forall, exists_prop, 𝒿] at abm
  obtain ⟨a, ha, b, hb, e, hne⟩ := abm
  have wa : 2 * (b - a) = 0 := by linear_combination -e
  have half : b - a = ((30 : ℕ) : Zm (2 * 30)) :=
    ((OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halves 30 (by norm_num) (b - a)).mp wa).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  set B' : Fs (Zm (2 * 30)) := B.image (fun x => x - a) with hB'
  have hvB' : IsValidMod B' := OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate B a hvB
  have h0B' : (0 : Zm (2 * 30)) ∈ B' := 𝒡.mpr ⟨a, ha, sub_self a⟩
  have h30B' : ((30 : ℕ) : Zm (2 * 30)) ∈ B' := 𝒡.mpr ⟨b, hb, half⟩
  have hB'c : #B' = 6 := by
    rw [hB', 𝒩 _ sub_left_injective, hB6]
  obtain ⟨C, hCc, hCdef, au, hvC⟩ := OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.merge_pair 30 (by norm_num) B' h0B' h30B' hvB'
  have hC5 : #C = 5 := by rw [hCc, hB'c]
  have hf30 : (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halfMap 30) = 𝓼 (dvd_mul_left 30 2) (Zm 30) := rfl
  rw [hf30] at hCdef au
  have h0C : (0 : Zm 30) ∈ C := by
    rw [hCdef]
    exact 𝒡.mpr ⟨0, 𝒜.mpr ⟨by decide, h0B'⟩, map_zero _⟩
  obtain ⟨lC, hlC, hCl⟩ := acf C hC5 h0C hvC
  obtain ⟨bs, hbs, hE⟩ := nn 30 (B'.erase ((30 : ℕ) : Zm (2 * 30))) au lC
    (by rw [← hCdef, hCl])
  set lB' := 30 :: jp 30 lC bs with hlB'
  have hB'l : B' = (lB'.map (𝓩 : ℕ -> Zm (2 * 30))).toFinset := by
    rw [hlB', 𝔫, 𝕙, ← hE, 𝓒 h30B']
  have wn : lB'.length = 6 := by
    simp [hlB', jp, 𝕖, hbs, ut lC hlC]
  have aby : (lB'.map (𝓩 : ℕ -> Zm (2 * 30))).Nodup := by
    apply fq
    rw [← hB'l, hB'c, 𝔷, wn]
  have ti := yr lC hlC bs (by rw [← hbs.trans (ut lC hlC)]; exact ib bs)
  rw [← hlB'] at ti
  unfold ok6 at ti
  rw [decide_eq_true (𝕆 _ aby)] at ti
  simp only at ti
  split at ti
  · next hk => exact cl w6 lB' aby wn hk (hB'l ▸ hvB')
  have hlB'6 : lB' ∈ L6 := ma _ _ ti
  have hna : (-a : Zm (2 * 30)) ∈ B' := 𝒡.mpr ⟨0, h0B, by ring⟩
  rw [hB'l] at hna
  simp only [𝓣, 𝓷] at hna
  obtain ⟨y, hy, hya⟩ := hna
  have hy60 : y < 60 := ((acd lB' hlB'6).2 y hy)
  set lB := lB'.map fun z => (z + 60 - y) % 60 with hlB
  have hBl : B = (lB.map (𝓩 : ℕ -> Zm 60)).toFinset := by
    ext t
    simp only [hlB, 𝖚, 𝓣, 𝓷, 𝕵]
    constructor
    · intro ht
      have : t - a ∈ B' := 𝒡.mpr ⟨t, ht, rfl⟩
      rw [hB'l] at this
      simp only [𝓣, 𝓷] at this
      obtain ⟨z, hz, hzt⟩ := this
      refine ⟨z, hz, ?_⟩
      rw [nf y z hy60]
      have hya' : ((y : ℕ) : Zm 60) = -a := hya
      have hzt' : ((z : ℕ) : Zm 60) = t - a := hzt
      rw [hya', hzt']
      ring
    · rintro ⟨z, hz, rfl⟩
      have hz' : ((z : ℕ) : Zm (2 * 30)) ∈ B' := by
        rw [hB'l]
        simp only [𝓣, 𝓷]
        exact ⟨z, hz, rfl⟩
      obtain ⟨t, ht, htz⟩ := 𝒡.mp hz'
      rw [nf y z hy60]
      have hya' : ((y : ℕ) : Zm 60) = -a := hya
      have htz' : t - a = ((z : ℕ) : Zm 60) := htz
      rw [hya', ← htz']
      simpa using ht
  obtain ⟨bs2, hbs2, hE2⟩ := nn 60 (A.erase ((60 : ℕ) : Zm (2 * 60))) fl lB
    (by rw [← hBdef, hBl])
  set lA := 60 :: jp 60 lB bs2 with hlA
  have hAl : A = (lA.map (𝓩 : ℕ -> Zm (2 * 60))).toFinset := by
    rw [hlA, 𝔫, 𝕙, ← hE2, 𝓒 h60]
  have hlB6 : lB.length = 6 := by simp [hlB, wn]
  have abn : lA.length = 7 := by
    simp [hlA, jp, 𝕖, hbs2, hlB6]
  have abx : (lA.map (𝓩 : ℕ -> Zm (2 * 60))).Nodup := by
    apply fq
    rw [← hAl, hA, 𝔷, abn]
  have wi := yp lB' hlB'6 y hy bs2 (by rw [← hbs2.trans hlB6]; exact ib bs2)
  rw [← hlB, ← hlA] at wi
  unfold ok7 at wi
  rw [decide_eq_true (𝕆 _ abx)] at wi
  simp only at wi
  exact cl w7 lA abx abn wi (hAl ▸ hv)
theorem main_proof : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H3 := by
  intro A hA h0 h60 hv
  exact core A hA h0 (by simpa using h60) hv
end OMA.Proof_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1_H3
theorem bx : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H3 :=
  OMA.Proof_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1_H3.main_proof
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.H3 :=
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.main ca bz bx
