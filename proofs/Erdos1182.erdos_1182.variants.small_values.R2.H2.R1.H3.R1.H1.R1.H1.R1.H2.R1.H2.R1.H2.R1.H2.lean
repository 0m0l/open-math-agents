import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @kumagi
/-! Exterior graphs with at least eight branching vertices. All induced
cycles of lengths 8 through 12 and the acyclic case admit kernel-checked
embeddings of the required eleven-vertex graph into the complement. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
namespace TwoAttachment
def target : SimpleGraph (Fin 11) :=
  { Adj := fun i j => i ≠ j ∧ (158495020111019088292975255562 : ℕ).testBit ((min i j).val*11+(max i j).val) = false,
    symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩,
    loopless := ⟨by simp⟩ }

def gate (x y d : Nat) (e : Bool) : Prop :=
  (x≤3 ∧ y≤3) ∨ (e=false ∧
    ((x≤2 ∧ y≤4) ∨ (y≤2 ∧ x≤4) ∨
     (x=3 ∧ y=4 ∧ 1≤d) ∨ (x=4 ∧ y=3 ∧ 1≤d) ∨
     (x=4 ∧ y=4 ∧ d=4)))
instance (x y d : Nat) (e : Bool) : Decidable (gate x y d e) := by unfold gate; infer_instance

noncomputable def graphGate (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21)) (x y : Fin 21) : Prop :=
  gate (S.filter (C.Adj x)).card (S.filter (C.Adj y)).card
    (S.filter (fun u=>C.Adj x u ∧ C.Adj y u)).card (decide (C.Adj x y))

end TwoAttachment
namespace ExteriorMatchingSimple
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem pair_order : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z), ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
        C.Adj l[i] l[j] → i/2=j/2 := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_pair_order
end ExteriorMatchingSimple
namespace NineStarMatching
def branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
    ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_branch : ∀ (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
 (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c), b=c := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_no_branch
def allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
  ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
    ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b
end NineStarMatching
namespace FourBranchStructure
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_branch_square : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
    (hxz : x≠z) (hyw : y≠w)
    (hbx : branch C ((univ : Finset (Fin 21))\S) x)
    (hby : branch C ((univ : Finset (Fin 21))\S) y)
    (hbz : branch C ((univ : Finset (Fin 21))\S) z)
    (hbw : branch C ((univ : Finset (Fin 21))\S) w)
    (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x), False := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_no_branch_square
end FourBranchStructure
namespace FiveCore
open NineStarMatching
def cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val

def mask (i j : Fin 11) : Bool :=
  (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_branch_cycle5 : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x : Fin 5 ↪ Fin 21)
    (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
    (hc : ∀ i j, cyc i j=true → C.Adj (x i) (x j)), False := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_f5_no_branch_cycle5
end FiveCore
namespace SixCycle
open NineStarMatching
def cyc (i j : Fin 6) : Bool := (i.val+1)%6==j.val || (j.val+1)%6==i.val
def side (i : Fin 6) : Bool := i.val%2==0
def opp (i : Fin 6) : Fin 6 := i+3

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem lift_mask : ∀ {n : Nat} (C : SimpleGraph (Fin 21)) (g : Fin n ↪ Fin 21)
    (ed : Fin n→Fin n→Bool) (f : Fin 11→Fin n) (hi : Function.Injective f)
    (hm : ∀ i j : Fin 11, ed (f i) (f j)=true→FiveCore.mask i j=true)
    (he : ∀ i j,C.Adj (g i) (g j)→ed i j=true), TwoAttachment.target ⊑ Cᶜ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_c6_lift_mask
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cycle_embeds : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x : Fin 6 ↪ Fin 21) (hx : ∀ i,x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
    (hc : ∀ i j,cyc i j=true→C.Adj (x i) (x j)), TwoAttachment.target ⊑ Cᶜ := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.cycle_gate
end SixCycle
namespace TwoAttachment
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem list_card {α : Type*} [DecidableEq α] (S : Finset α) (p : α→Prop)
    [DecidablePred p] : (S.toList.filter (fun x=>decide (p x))).length=(S.filter p).card := by
  have hEq : (S.toList.filter (fun x=>decide (p x))).toFinset=S.filter p := by
    ext x
    simp
  rw [←hEq,List.toFinset_card_of_nodup ((S.nodup_toList).filter _)]

end TwoAttachment
namespace NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem large_attachment_not_branch : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=9)
    (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ TwoAttachment.graphGate C S a b)
    (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card), ¬ branch C ((univ : Finset (Fin 21)) \ S) x := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_large_attachment_not_branch
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem adj_attach_disjoint : ∀ (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b), Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packed_adj_attach_disjoint
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem not_two_low (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (a b : Fin 21) (ha : a∉S) (hb : b∉S) (hne : a≠b)
    (hlo : (S.filter (C.Adj a)).card≤3) : 4≤(S.filter (C.Adj b)).card := by
  by_contra h
  exact hg a b ha hb hne (Or.inl ⟨hlo,by omega⟩)

/- A low attachment of at most two, on a nonedge, excludes a second attachment at most four. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem nonadj_low (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (a b : Fin 21) (ha : a∉S) (hb : b∉S) (hne : a≠b)
    (hn : ¬C.Adj a b) (hla : (S.filter (C.Adj a)).card≤2) :
    5≤(S.filter (C.Adj b)).card := by
  classical
  by_contra h
  apply hg a b ha hb hne
  unfold TwoAttachment.graphGate TwoAttachment.gate
  exact Or.inr ⟨decide_eq_false_iff_not.mpr hn,Or.inl ⟨hla,by omega⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem distinct_small_attachments (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ TwoAttachment.graphGate C S a b)
    (ht : C.CliqueFree 3) (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
    (hsize : (S.filter (C.Adj x)).card=4) :
    S.filter (C.Adj x)≠S.filter (C.Adj y) := by
  classical
  intro he
  have hI : S.filter (fun u=>C.Adj x u ∧ C.Adj y u)=S.filter (C.Adj x) := by
    ext u
    constructor
    · intro h
      obtain ⟨h1,h2⟩:=mem_filter.mp h
      exact mem_filter.mpr ⟨h1,h2.1⟩
    · intro h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,(mem_filter.mp (he ▸ h)).2⟩
  have hn : ¬C.Adj x y := by
    intro ha
    obtain ⟨u,hu⟩:=card_pos.mp (by omega : 0<(S.filter (C.Adj x)).card)
    exact (C.isIndepSet_neighborSet_of_triangleFree ht u)
      (mem_filter.mp hu).2.symm (mem_filter.mp (he ▸ hu)).2.symm hxy ha
  apply hgate x y hx hy hxy
  unfold TwoAttachment.graphGate TwoAttachment.gate
  rw [hI,hsize,←he,hsize]
  simp [hn]

end NineStarMatching
open Finset SimpleGraph
open scoped Classical
namespace BEight
open NineStarMatching

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all_branch_four (C : SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9)
    (hg:∀ a b : Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (hB:7≤(((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card) :
    ∀ w∈((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S)),
      (S.filter (C.Adj w)).card=4 := by
  classical
  let T:=(univ : Finset (Fin 21))\S
  let B:=T.filter (branch C T)
  let A (v:Fin 21):=S.filter (C.Adj v)
  have hT:T.card=12:=by simp [T,card_sdiff_of_subset (subset_univ _),hS]
  have hBT:B⊆T:=filter_subset _ _
  have hB7:7≤B.card:=hB
  have hnS (v:Fin 21) (hv:v∈B): v∉S :=(mem_sdiff.mp (hBT hv)).2
  have h4 (v:Fin 21) (hv:v∈B): (A v).card≤4 := by
    by_contra! hh
    exact large_attachment_not_branch C ht S hS hg v (hnS v hv) hh (mem_filter.mp hv).2
  intro w hw
  change w∈B at hw
  change (A w).card=4
  by_contra hne
  have hwlo:(A w).card≤3:=by have h:=h4 w hw;omega
  have hhigh (v:Fin 21) (hv:v∈B.erase w) : (A v).card=4 := by
    have h:=not_two_low C S hg w v (hnS w hw) (hnS v (mem_of_mem_erase hv)) (mem_erase.mp hv).1.symm hwlo
    have hh:=h4 v (mem_of_mem_erase hv)
    change 4≤(A v).card at h
    omega
  have hnon (u v:Fin 21) (hu:u∈B.erase w) (hv:v∈B.erase w) : ¬C.Adj u v := by
    intro huv
    by_cases hlo:(A w).card≤2
    · have hah (z:Fin 21) (hz:z∈B.erase w):C.Adj w z:=by
        by_contra hn
        have hp:=nonadj_low C S hg w z (hnS w hw) (hnS z (mem_of_mem_erase hz)) (mem_erase.mp hz).1.symm hn hlo
        have hh:=hhigh z hz
        change 5≤(A z).card at hp
        omega
      exact (C.isIndepSet_neighborSet_of_triangleFree ht w) (hah u hu) (hah v hv) huv.ne huv
    · have hw3:(A w).card=3:=by omega
      have hdis (z:Fin 21) (hz:z∈B.erase w):Disjoint (A w) (A z) := by
        by_cases hh:C.Adj w z
        · exact adj_attach_disjoint C ht S w z hh
        · by_contra hn
          have hi:0<(A w∩A z).card := by
            by_contra! hs
            exact hn (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
          apply hg w z (hnS w hw) (hnS z (mem_of_mem_erase hz)) (mem_erase.mp hz).1.symm
          unfold TwoAttachment.graphGate TwoAttachment.gate
          have he:S.filter (fun t=>C.Adj w t∧C.Adj z t)=A w∩A z:=by ext t;simp [A,and_assoc,and_left_comm,and_comm]
          rw [he]
          exact Or.inr ⟨decide_eq_false_iff_not.mpr hh,Or.inr (Or.inr (Or.inl ⟨hw3,hhigh z hz,by omega⟩))⟩
      have hsub (z:Fin 21) (hz:z∈B.erase w) : A z⊆S\A w := by
        intro a ha
        exact mem_sdiff.mpr ⟨(mem_filter.mp ha).1,fun h=>Finset.disjoint_left.mp (hdis z hz) h ha⟩
      have hcard: (S\A w).card=6:=by rw [card_sdiff_of_subset (show A w⊆S from filter_subset _ _),hS,hw3]
      have hUV:=card_le_card (union_subset (hsub u hu) (hsub v hv))
      have hd:Disjoint (A u) (A v):=adj_attach_disjoint C ht S u v huv
      rw [card_union_of_disjoint hd,hcard,hhigh u hu,hhigh v hv] at hUV
      omega
  have hex (v:Fin 21) (hv:v∈B.erase w) : ∃ z∈T\B,C.Adj v z := by
    obtain ⟨u,hu,z,hz,hn,ha,hb⟩:=(mem_filter.mp (mem_of_mem_erase hv)).2
    by_contra h
    have um:u∈B:=by by_contra hn;exact h ⟨u,mem_sdiff.mpr ⟨hu,hn⟩,ha⟩
    have zm:z∈B:=by by_contra hn;exact h ⟨z,mem_sdiff.mpr ⟨hz,hn⟩,hb⟩
    have huw:u=w:=by by_contra hh;exact hnon v u hv (mem_erase.mpr ⟨hh,um⟩) ha
    have hzw:z=w:=by by_contra hh;exact hnon v z hv (mem_erase.mpr ⟨hh,zm⟩) hb
    exact hn (huw.trans hzw.symm)
  let f:↥(B.erase w)→↥(T\B):=fun v=>⟨Classical.choose (hex v v.property),(Classical.choose_spec (hex v v.property)).1⟩
  have hf:Function.Injective f:=by
    intro u v he
    apply Subtype.ext
    have hEq: (f u:Fin 21)=(f v:Fin 21):=congrArg Subtype.val he
    have hfu:C.Adj (u:Fin 21) (f u:Fin 21):=(Classical.choose_spec (hex u u.property)).2
    have hfv:C.Adj (v:Fin 21) (f v:Fin 21):=(Classical.choose_spec (hex v v.property)).2
    have hfn:¬branch C T (f u:Fin 21):=fun hb=>(mem_sdiff.mp (f u).property).2 (mem_filter.mpr ⟨(mem_sdiff.mp (f u).property).1,hb⟩)
    exact no_branch C T _ _ _ hfn (hBT (mem_of_mem_erase u.property)) (hBT (mem_of_mem_erase v.property)) hfu.symm (hEq ▸ hfv.symm)
  have hc:=Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem hw,card_sdiff_of_subset hBT,hT] at hc
  omega

end BEight
open Finset SimpleGraph
open scoped Classical
namespace BEight
open NineStarMatching

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem two_hop (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9)
    (x y z:Fin 21)
    (hx:(S.filter (C.Adj x)).card=4) (hy:(S.filter (C.Adj y)).card=4)
    (hz:(S.filter (C.Adj z)).card=4)
    (hxy:C.Adj x y) (hyz:C.Adj y z):
    ((S.filter (C.Adj x))\(S.filter (C.Adj z))).card≤1 := by
  classical
  let A:=S.filter (C.Adj x)
  let B:=S.filter (C.Adj y)
  let D:=S.filter (C.Adj z)
  have hB:(S\B).card=5:=by rw [card_sdiff_of_subset (show B⊆S from filter_subset _ _),hS,hy]
  have hsub (u:Fin 21) (h:C.Adj y u) : S.filter (C.Adj u)⊆ S\B := by
    intro a ha
    exact mem_sdiff.mpr ⟨(mem_filter.mp ha).1,fun hh=>Finset.disjoint_left.mp (adj_attach_disjoint C ht S y u h) hh ha⟩
  have hA:A⊆S\B:=hsub x hxy.symm
  have hD:D⊆S\B:=hsub z hyz
  have hU:=card_le_card (union_subset hA hD)
  rw [hB] at hU
  have hd:Disjoint (A\D) D := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp ha).2 hb
  have he:(A\D)∪D=A∪D := by ext t; simp only [mem_union,mem_sdiff]; tauto
  rw [←he,card_union_of_disjoint hd,hz] at hU
  exact (by omega : (A\D).card≤1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem no_seven (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9)
    (x:Fin 7→Fin 21)
    (hcard:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i,C.Adj (x i) (x (i+1))) : False := by
  classical
  let A (i:Fin 7):=S.filter (C.Adj (x i))
  have h0:(A 0\A 2).card≤1:=two_hop C ht S hS (x 0) (x 1) (x 2) (hcard 0) (hcard 1) (hcard 2) (hedge 0) (hedge 1)
  have h2:(A 2\A 4).card≤1:=two_hop C ht S hS (x 2) (x 3) (x 4) (hcard 2) (hcard 3) (hcard 4) (hedge 2) (hedge 3)
  have h4:(A 4\A 6).card≤1:=two_hop C ht S hS (x 4) (x 5) (x 6) (hcard 4) (hcard 5) (hcard 6) (hedge 4) (hedge 5)
  have hdis:Disjoint (A 0) (A 6):=(adj_attach_disjoint C ht S (x 6) (x 0) (hedge 6)).symm
  have hsub:A 0⊆(A 0\A 2)∪(A 2\A 4)∪(A 4\A 6) := by
    intro a ha
    by_cases h:a∈A 2
    · by_cases hh:a∈A 4
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,fun h=>Finset.disjoint_left.mp hdis ha h⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,hh⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩))
  have hc:=card_le_card hsub
  have hU:=card_union_le ((A 0\A 2)∪(A 2\A 4)) (A 4\A 6)
  have hV:=card_union_le (A 0\A 2) (A 2\A 4)
  have hh : (A 0).card=4:=hcard 0
  omega

end BEight
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle

def edge (k:Nat) (m:List Nat) (i j:Fin (9+k)):Bool :=
  if i=j then false else
  let a:=(min i j).val
  let b:=(max i j).val
  if b<9 then false
  else if a<9 then m[a]!.testBit (b-9)
  else (b-a==1 || b-a==k-1)

def decode (k n:Nat) (i:Fin 11):Fin (9+k):=⟨(n/32^i.val%32)%(9+k),Nat.mod_lt _ (by omega)⟩

def good (k:Nat) (m:List Nat) (n:Nat):Prop :=
  Function.Injective (decode k n) ∧ ∀ i j:Fin 11,
    edge k m (decode k n i) (decode k n j)=true→FiveCore.mask i j=true

instance (k:Nat) (m:List Nat) (n:Nat):Decidable (good k m n):=by unfold good;infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem lift (k:Nat) (m:List Nat) (n:Nat) (h:good k m n) (C:SimpleGraph (Fin 21))
    (g:Fin (9+k) ↪ Fin 21) (hg:∀ i j,C.Adj (g i) (g j)→edge k m i j=true):
    TwoAttachment.target ⊑ Cᶜ :=
  SixCycle.lift_mask C g (edge k m) (decode k n) h.1 h.2 hg

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def certified (k:Nat) (rows:List (List Nat×Nat)):Prop := rows.all (fun z=>decide (good k z.1 z.2))=true
instance (k:Nat) (rows:List (List Nat×Nat)):Decidable (certified k rows):=by unfold certified;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem lookup_good (k:Nat) (rows:List (List Nat×Nat)) (m:List Nat)
    (hcert:certified k rows) (hm:m∈rows.map Prod.fst) : ∃ n,good k m n := by
  obtain ⟨z,hz,he⟩:=List.mem_map.mp hm
  have h:=List.all_eq_true.mp hcert z hz
  exact ⟨z.2,he ▸ of_decide_eq_true h⟩
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle

def cnt (p:List Nat) (i:Nat):Nat := (p.filter (fun m=>m.testBit i)).length
def weight (k m:Nat):Nat := ((List.range k).filter (fun i=>m.testBit i)).length
def cost (k m:Nat):Nat := k/2-weight k m
def maskOK (k m:Nat):Bool :=
  decide (m<2^k ∧ weight k m≤k/2) &&
    (List.range k).all fun i=> !(m.testBit i && m.testBit ((i+1)%k))
def before (k a b:Nat):Prop := cost k a < cost k b ∨ (cost k a=cost k b ∧ a≤b)
instance (k a b:Nat):Decidable (before k a b):=by unfold before;infer_instance
def nextOK (k:Nat) (lo:Option Nat) (a:Nat):Bool :=
  match lo with | none=>true | some b=>decide (before k b a)
def fit (k n:Nat) (p:List Nat):Bool :=
  (List.range k).all fun i=>decide (cnt p i≤4 ∧ 4≤cnt p i+n)
def distinctRows (k:Nat) (p:List Nat):Bool :=
  (List.range k).all fun i=>(List.range k).all fun j=>
    decide (i=j) || p.any (fun m=>m.testBit i != m.testBit j)
def masks (k:Nat):List Nat := (List.range (2^k)).filter (maskOK k)
def gen (k:Nat) : Nat→Nat→Option Nat→List Nat→List (List Nat)
  | 0,d,_,p => if d=0 && fit k 0 p && distinctRows k p then [p] else []
  | n+1,d,lo,p =>
    ((masks k).filter (fun a=>nextOK k lo a && decide (cost k a*(n+1)≤d) && fit k n (p++[a]))).flatMap
      fun a=>gen k n (d-cost k a) (some a) (p++[a])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem before_cost (k a b:Nat) (h:before k a b) : cost k a≤cost k b := by
  unfold before at h
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem sum_lower (l:List Nat) (k a:Nat) (h:∀ b∈l,cost k a≤cost k b) :
    cost k a*l.length≤(l.map (cost k)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1:=h b (by simp)
    have h2:=ih (fun i hi=>h i (by simp [hi]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem gen_complete (k:Nat) (l p:List Nat) (lo:Option Nat) (d:Nat)
    (hm:∀ a∈l,maskOK k a=true)
    (hs:l.Pairwise (before k))
    (hl:∀ a∈l,nextOK k lo a=true)
    (hd:d=(l.map (cost k)).sum)
    (hrow:∀ i<k,cnt (p++l) i=4)
    (hdis:distinctRows k (p++l)=true) :
    p++l∈gen k l.length d lo p := by
  induction l generalizing p lo d with
  | nil =>
    have hd':d=0:=by simpa using hd
    have hf:fit k 0 p=true:=by
      unfold fit
      apply List.all_eq_true.mpr
      intro i hi
      have h:=hrow i (List.mem_range.mp hi)
      simp only [List.append_nil] at h
      simp [h]
    simpa [gen,hd',hf] using (show distinctRows k p=true by simpa using hdis)
  | cons a l ih =>
    have hma:=hm a (by simp)
    have hlo:=hl a (by simp)
    have hsort:=List.pairwise_cons.mp hs
    have hd':d=cost k a+(l.map (cost k)).sum:=by simpa using hd
    have hcost : cost k a * (l.length+1)≤d:=by
      have hh:=sum_lower l k a (fun b hb=>before_cost k a b (hsort.1 b hb))
      rw [Nat.mul_succ]
      omega
    have hf:fit k l.length (p++[a])=true:=by
      unfold fit
      apply List.all_eq_true.mpr
      intro i hi
      have hr:=hrow i (List.mem_range.mp hi)
      have he:cnt ((p++[a])++l) i=cnt (p++[a]) i+cnt l i:=by simp only [cnt,List.filter_append,List.length_append]
      rw [List.append_assoc] at he
      change cnt (p++a::l) i = _ at he
      rw [hr] at he
      have hlen:cnt l i≤l.length:=List.length_filter_le _ _
      exact decide_eq_true (by omega)
    have hmem:a∈masks k:=by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_,hma⟩
      have hh:=hma
      simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact hh.1.1
    have hh : (p++[a])++l∈gen k l.length (d-cost k a) (some a) (p++[a]) := by
      apply ih (p:=p++[a]) (lo:=some a)
      · intro b hb;exact hm b (by simp [hb])
      · exact hsort.2
      · intro b hb;exact decide_eq_true (hsort.1 b hb)
      · omega
      · intro i hi;simpa [List.append_assoc] using hrow i hi
      · simpa [List.append_assoc] using hdis
    simp only [List.length_cons,gen,List.mem_flatMap,List.mem_filter]
    exact ⟨a,⟨hmem,by simp [hlo,hcost,hf]⟩,by simpa [List.append_assoc] using hh⟩

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def genOn (k:Nat) (ms:List Nat) : Nat→Nat→Option Nat→List Nat→List (List Nat)
  | 0,d,_,p => if d=0 && fit k 0 p && distinctRows k p then [p] else []
  | n+1,d,lo,p =>
    (ms.filter (fun a=>nextOK k lo a && decide (cost k a*(n+1)≤d) && fit k n (p++[a]))).flatMap
      fun a=>genOn k ms n (d-cost k a) (some a) (p++[a])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem genOn_complete (k:Nat) (ms:List Nat) (l p:List Nat) (lo:Option Nat) (d:Nat)
    (hm:∀ a∈l,a∈ms)
    (hs:l.Pairwise (before k))
    (hl:∀ a∈l,nextOK k lo a=true)
    (hd:d=(l.map (cost k)).sum)
    (hrow:∀ i<k,cnt (p++l) i=4)
    (hdis:distinctRows k (p++l)=true) :
    p++l∈genOn k ms l.length d lo p := by
  induction l generalizing p lo d with
  | nil =>
    have hd':d=0:=by simpa using hd
    have hf:fit k 0 p=true:=by
      unfold fit
      apply List.all_eq_true.mpr
      intro i hi
      have h:=hrow i (List.mem_range.mp hi)
      simp only [List.append_nil] at h
      simp [h]
    simpa [genOn,hd',hf] using (show distinctRows k p=true by simpa using hdis)
  | cons a l ih =>
    have hma:=hm a (by simp)
    have hlo:=hl a (by simp)
    have hsort:=List.pairwise_cons.mp hs
    have hd':d=cost k a+(l.map (cost k)).sum:=by simpa using hd
    have hcost : cost k a * (l.length+1)≤d:=by
      have hh:=sum_lower l k a (fun b hb=>before_cost k a b (hsort.1 b hb))
      rw [Nat.mul_succ]
      omega
    have hf:fit k l.length (p++[a])=true:=by
      unfold fit
      apply List.all_eq_true.mpr
      intro i hi
      have hr:=hrow i (List.mem_range.mp hi)
      have he:cnt ((p++[a])++l) i=cnt (p++[a]) i+cnt l i:=by simp only [cnt,List.filter_append,List.length_append]
      rw [List.append_assoc] at he
      change cnt (p++a::l) i = _ at he
      rw [hr] at he
      have hlen:cnt l i≤l.length:=List.length_filter_le _ _
      exact decide_eq_true (by omega)
    have hmem:a∈ms:=hma
    have hh : (p++[a])++l∈genOn k ms l.length (d-cost k a) (some a) (p++[a]) := by
      apply ih (p:=p++[a]) (lo:=some a)
      · intro b hb;exact hm b (by simp [hb])
      · exact hsort.2
      · intro b hb;exact decide_eq_true (hsort.1 b hb)
      · omega
      · intro i hi;simpa [List.append_assoc] using hrow i hi
      · simpa [List.append_assoc] using hdis
    simp only [List.length_cons,genOn,List.mem_flatMap,List.mem_filter]
    exact ⟨a,⟨hmem,by simp [hlo,hcost,hf]⟩,by simpa [List.append_assoc] using hh⟩

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle

def rowDiff (p:List Nat) (i j:Nat):Bool :=
  p.any (fun m=>m.testBit i != m.testBit j)

def compatible (k n:Nat) (p:List Nat):Bool :=
  (List.range k).all fun i=>
    decide (cnt p i<4 ∧ 4<cnt p i+n) ||
      (List.range k).all fun j=>decide (i=j) || rowDiff p i j

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem count_append (p l:List Nat) (i:Nat) :
    cnt (p++l) i=cnt p i+cnt l i := by simp only [cnt,List.filter_append,List.length_append]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem same_count (p:List Nat) (i j:Nat) (h:rowDiff p i j=false) : cnt p i=cnt p j := by
  unfold rowDiff at h
  have he : ∀ m∈p,m.testBit i=m.testBit j := by
    intro m hm
    by_contra hn
    have htrue : p.any (fun a=>a.testBit i != a.testBit j)=true :=
      List.any_eq_true.mpr ⟨m,hm,by simpa using hn⟩
    rw [h] at htrue
    contradiction
  have hfilters : p.filter (fun m=>m.testBit i)=p.filter (fun m=>m.testBit j) :=
    List.filter_congr he
  exact congrArg List.length hfilters

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem compatible_of_completion (k:Nat) (p l:List Nat)
    (hrow:∀ i<k,cnt (p++l) i=4)
    (hd:distinctRows k (p++l)=true) : compatible k l.length p=true := by
  unfold compatible
  apply List.all_eq_true.mpr
  intro i hi
  by_cases hh:cnt p i<4 ∧ 4<cnt p i+l.length
  · simp [hh]
  · simp only [hh,decide_false,Bool.false_or]
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hij:i=j
    · simp [hij]
    · simp only [hij,decide_false,Bool.false_or]
      by_contra hf
      have hfalse:rowDiff p i j=false := Bool.eq_false_iff.mpr hf
      have hcnt:=same_count p i j hfalse
      have hfull:=List.all_eq_true.mp (List.all_eq_true.mp hd i hi) j hj
      simp only [hij,decide_false,Bool.false_or,List.any_append] at hfull
      change (rowDiff p i j || rowDiff l i j)=true at hfull
      rw [hfalse,Bool.false_or] at hfull
      obtain ⟨m,hm,hbit⟩:=List.any_eq_true.mp hfull
      have hri:=hrow i (List.mem_range.mp hi)
      have hrj:=hrow j (List.mem_range.mp hj)
      rw [count_append] at hri hrj
      have he:cnt l i=cnt l j:=by omega
      -- A differing suffix bit gives a positive count in one row and a missing bit in the other.
      have hbound (a b:Nat) (ha:m.testBit a=true) (hb:m.testBit b=false) :
          0<cnt l a ∧ cnt l b<l.length := by
        have hmem:m∈l.filter (fun z=>z.testBit a):=List.mem_filter.mpr ⟨hm,ha⟩
        have hpos:0<cnt l a:=by
          exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
        have hmiss:m∉l.filter (fun z=>z.testBit b):=by simp [List.mem_filter,hb]
        have hlen:cnt l b<l.length:=by
          unfold cnt
          exact List.length_filter_lt_length_iff_exists.mpr ⟨m,hm,by simp [hb]⟩
        exact ⟨hpos,hlen⟩
      cases hi0:m.testBit i <;> cases hj0:m.testBit j <;> simp [hi0,hj0] at hbit
      · have hb:=hbound j i hj0 hi0
        omega
      · have hb:=hbound i j hi0 hj0
        omega

def genPruned (k:Nat) (ms:List Nat) : Nat→Nat→Option Nat→List Nat→List (List Nat)
  | 0,d,_,p => if d=0 && fit k 0 p && distinctRows k p then [p] else []
  | n+1,d,lo,p =>
    (ms.filter (fun a=>nextOK k lo a && decide (cost k a*(n+1)≤d) &&
       fit k n (p++[a]) && compatible k n (p++[a]))).flatMap
      fun a=>genPruned k ms n (d-cost k a) (some a) (p++[a])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem genPruned_complete (k:Nat) (ms:List Nat) (l p:List Nat) (lo:Option Nat) (d:Nat)
    (hm:∀ a∈l,a∈ms)
    (hs:l.Pairwise (before k))
    (hl:∀ a∈l,nextOK k lo a=true)
    (hd:d=(l.map (cost k)).sum)
    (hrow:∀ i<k,cnt (p++l) i=4)
    (hdis:distinctRows k (p++l)=true) :
    p++l∈genPruned k ms l.length d lo p := by
  induction l generalizing p lo d with
  | nil =>
    have hd':d=0:=by simpa using hd
    have hf:fit k 0 p=true:=by
      unfold fit
      apply List.all_eq_true.mpr
      intro i hi
      have h:=hrow i (List.mem_range.mp hi)
      simp only [List.append_nil] at h
      simp [h]
    simpa [genPruned,hd',hf] using (show distinctRows k p=true by simpa using hdis)
  | cons a l ih =>
    have hma:=hm a (by simp)
    have hlo:=hl a (by simp)
    have hsort:=List.pairwise_cons.mp hs
    have hd':d=cost k a+(l.map (cost k)).sum:=by simpa using hd
    have hcost : cost k a * (l.length+1)≤d:=by
      have hh:=sum_lower l k a (fun b hb=>before_cost k a b (hsort.1 b hb))
      rw [Nat.mul_succ]
      omega
    have hf:fit k l.length (p++[a])=true:=by
      unfold fit
      apply List.all_eq_true.mpr
      intro i hi
      have hr:=hrow i (List.mem_range.mp hi)
      have he:=count_append (p++[a]) l i
      rw [List.append_assoc] at he
      change cnt (p++a::l) i = _ at he
      rw [hr] at he
      have hlen:cnt l i≤l.length:=List.length_filter_le _ _
      exact decide_eq_true (by omega)
    have hc:compatible k l.length (p++[a])=true :=
      compatible_of_completion k (p++[a]) l (by simpa [List.append_assoc] using hrow)
        (by simpa [List.append_assoc] using hdis)
    have hh : (p++[a])++l∈genPruned k ms l.length (d-cost k a) (some a) (p++[a]) := by
      apply ih (p:=p++[a]) (lo:=some a)
      · intro b hb;exact hm b (by simp [hb])
      · exact hsort.2
      · intro b hb;exact decide_eq_true (hsort.1 b hb)
      · omega
      · intro i hi;simpa [List.append_assoc] using hrow i hi
      · simpa [List.append_assoc] using hdis
    simp only [List.length_cons,genPruned,List.mem_flatMap,List.mem_filter]
    exact ⟨a,⟨hma,by simp [hlo,hcost,hf,hc]⟩,by simpa [List.append_assoc] using hh⟩

end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle

def tag {k:Nat} (p:Fin k→Bool):Nat :=
  (BitVec.ofBoolListLE (List.ofFn p)).toNat

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem tag_bound {k:Nat} (p:Fin k→Bool):tag p<2^k := by
  unfold tag
  simpa using (BitVec.toNat_lt_twoPow_of_le (x:=BitVec.ofBoolListLE (List.ofFn p)) (n:=k) (by simp))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem tag_bit {k:Nat} (p:Fin k→Bool) (i:Fin k):(tag p).testBit i.val=p i := by
  unfold tag
  rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem (List.ofFn p) false (by simpa using i.isLt),List.getElem_ofFn]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem weight_card (k m:Nat) :
    weight k m = ((univ : Finset (Fin k)).filter (fun i=>m.testBit i.val=true)).card := by
  classical
  let R := (Finset.range k).filter (fun i=>m.testBit i=true)
  let B := (univ : Finset (Fin k)).filter (fun i=>m.testBit i.val=true)
  have h : B.image Fin.val=R := by
    ext a
    simp only [B,R,mem_image,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨i.isLt,h⟩
    · rintro ⟨ha,h⟩
      exact ⟨⟨a,ha⟩,h,rfl⟩
  have hc := card_image_of_injective B Fin.val_injective
  rw [h] at hc
  have hl: ((List.range k).filter (fun i=>m.testBit i)).toFinset=R := by
    ext a
    simp [R]
  rw [←hl, List.toFinset_card_of_nodup ((List.nodup_range).filter _)] at hc
  exact hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem weight_cap (k m:Nat) (hk:0<k)
    (h:∀ i<k, ¬(m.testBit i=true ∧ m.testBit ((i+1)%k)=true)) :
    weight k m≤k/2 := by
  classical
  letI : NeZero k:=⟨by omega⟩
  let B:=(univ : Finset (Fin k)).filter (fun i=>m.testBit i.val=true)
  let f:Fin k→Fin k:=fun i=>i+1
  have hf:Function.Injective f:=fun x y h=>add_right_cancel h
  have hd:Disjoint B (B.image f):=by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hbB,rfl⟩:=mem_image.mp hb
    have h1: m.testBit b.val=true := (mem_filter.mp hbB).2
    have h2: m.testBit (f b).val=true := (mem_filter.mp ha).2
    change m.testBit ((b.val+(1:Fin k).val)%k)=true at h2
    have hval:(1:Fin k).val=1%k:=rfl
    rw [hval,Nat.add_mod_mod] at h2
    exact h b.val b.isLt ⟨h1,h2⟩
  have hc:=card_le_card (subset_univ (B∪B.image f))
  rw [card_union_of_disjoint hd,card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hc
  rw [weight_card]
  change B.card≤k/2
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem filter_length_sum (l:List Nat) (p:Nat→Bool) :
    (l.filter p).length=(l.map fun i=>(p i).toNat).sum := by
  induction l with
  | nil=>simp
  | cons a l ih=>cases h:p a <;> simp [List.filter_cons,h,ih] <;> omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem sum_weight (k:Nat) (l:List Nat) :
    (l.map (weight k)).sum=((List.range k).map (cnt l)).sum := by
  induction l with
  | nil=>
    simp only [List.map_nil,List.sum_nil]
    rw [show (List.range k).map (cnt [])=(List.range k).map (fun _=>0) from List.map_congr_left (fun i _=>by rfl)]
    simp
  | cons a l ih=>
    have hcnt (i:Nat):cnt (a::l) i=(a.testBit i).toNat+cnt l i := by
      cases h:a.testBit i <;> simp [cnt,List.filter_cons,h] <;> omega
    have hh:(List.range k).map (cnt (a::l))=(List.range k).map (fun i=>(a.testBit i).toNat+cnt l i):=
      List.map_congr_left (fun i _=>hcnt i)
    rw [hh,List.map_cons,List.sum_cons,ih,show weight k a=((List.range k).map (fun i=>(a.testBit i).toNat)).sum from filter_length_sum _ _]
    induction List.range k with
    | nil=>simp
    | cons b r ihr=>simp only [List.map_cons,List.sum_cons] at *; omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem total_cost (k:Nat) (l:List Nat) (hl:l.length=9)
    (hw:∀ m∈l,weight k m≤k/2) (hr:∀ i<k,cnt l i=4) :
    (l.map (cost k)).sum=9*(k/2)-4*k := by
  have ht:(l.map (cost k)).sum + (l.map (weight k)).sum=l.length*(k/2):=by
    clear hl hr
    induction l with
    | nil=>simp
    | cons a l ih=>
      have ha:=hw a (by simp)
      have hh:=ih (fun m hm=>hw m (by simp [hm]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      unfold cost at *
      omega
  have hsum:((List.range k).map (cnt l)).sum=4*k:=by
    rw [show (List.range k).map (cnt l)=(List.range k).map (fun _=>4) from List.map_congr_left (fun i hi=>hr i (List.mem_range.mp hi))]
    simp [List.map_const,List.sum_replicate,Nat.mul_comm]
  rw [sum_weight,hsum,hl] at ht
  omega

end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle
open NineStarMatching

noncomputable def code {k:Nat} (C:SimpleGraph (Fin 21)) (x:Fin k→Fin 21) (u:Fin 21):Nat :=
  tag (fun i=>decide (C.Adj (x i) u))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem code_bit {k:Nat} (C:SimpleGraph (Fin 21)) (x:Fin k→Fin 21) (u:Fin 21) (i:Fin k) :
    (code C x u).testBit i.val=decide (C.Adj (x i) u):=tag_bit _ _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem code_bound {k:Nat} (C:SimpleGraph (Fin 21)) (x:Fin k→Fin 21) (u:Fin 21) :
    code C x u<2^k:=tag_bound _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem before_trans (k a b c:Nat) (h1:before k a b) (h2:before k b c) : before k a c:=by
  unfold before at *
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem before_total (k a b:Nat) : before k a b ∨ before k b a:=by
  unfold before
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual_cycle (k:Nat) (hk:8≤k) (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin k ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩))
    (hchord:∀ i j:Fin k,C.Adj (x i) (x j)→ (i.val+1)%k=j.val ∨ (j.val+1)%k=i.val)
    (cover:∀ m:List Nat,m.length=9→
      (∀ a∈m,maskOK k a=true)→m.Pairwise (before k)→
      (∀ i<k,cnt m i=4)→distinctRows k m=true→∃ n,good k m n) :
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  let l:=S.toList.mergeSort (fun a b=>decide (before k (code C x a) (code C x b)))
  let m:=l.map (code C x)
  have hp:l.Perm S.toList:=List.mergeSort_perm _ _
  have hl:l.length=9:=hp.length_eq.trans (by simp [hS])
  have hn:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
  have hs (u:Fin 21):u∈l ↔ u∈S:=hp.mem_iff.trans Finset.mem_toList
  have hm9:m.length=9:=by simp [m,hl]
  have horder:m.Pairwise (before k):=by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le:=fun a b:Fin 21=>decide (before k (code C x a) (code C x b)))
      (fun a b c h1 h2=>decide_eq_true (before_trans k _ _ _ (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b=>by rcases before_total k (code C x a) (code C x b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hmask:∀ a∈m,maskOK k a=true := by
    intro a ha
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
    have hbit (i:Nat) (hi:i<k) :
        ¬((code C x u).testBit i=true ∧ (code C x u).testBit ((i+1)%k)=true) := by
      intro h
      let j:Fin k:=⟨i,hi⟩
      let j':Fin k:=⟨(i+1)%k,Nat.mod_lt _ (by omega)⟩
      have h1:(code C x u).testBit j.val=decide (C.Adj (x j) u):=code_bit C x u j
      have h2:(code C x u).testBit j'.val=decide (C.Adj (x j') u):=code_bit C x u j'
      have ha:C.Adj (x j) u:=of_decide_eq_true (h1.symm.trans h.1)
      have hb:C.Adj (x j') u:=of_decide_eq_true (h2.symm.trans h.2)
      exact (C.isIndepSet_neighborSet_of_triangleFree ht u) ha.symm hb.symm (hedge j).ne (hedge j)
    unfold maskOK
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨code_bound C x u,weight_cap k _ (by omega) hbit⟩,?_⟩
    apply List.all_eq_true.mpr
    intro i hi
    have hh:=hbit i (List.mem_range.mp hi)
    cases ha:(code C x u).testBit i <;> cases hb:(code C x u).testBit ((i+1)%k) <;> simp_all
  have hcnt:∀ i<k,cnt m i=4:=by
    intro i hi
    let j:Fin k:=⟨i,hi⟩
    unfold cnt
    rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map]
    change (l.filter (fun u=>(code C x u).testBit i)).length=4
    rw [show (fun u=>(code C x u).testBit i)=(fun u=>decide (C.Adj (x j) u)) from funext (fun u=>code_bit C x u j),
      (hp.filter _).length_eq,TwoAttachment.list_card]
    exact hc j
  have hd:distinctRows k m=true:=by
    unfold distinctRows
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases h:i=j
    · simp [h]
    · simp only [h,decide_false,Bool.false_or]
      by_contra hh
      have hfalse:m.any (fun a=>a.testBit i != a.testBit j)=false:=Bool.eq_false_iff.mpr hh
      let a:Fin k:=⟨i,List.mem_range.mp hi⟩
      let b:Fin k:=⟨j,List.mem_range.mp hj⟩
      have hab:a≠b:=fun he=>h (congrArg Fin.val he)
      apply distinct_small_attachments C S hg ht (x a) (x b) (hx a) (hx b) (x.injective.ne hab) (hc a)
      ext u
      have hdif (hu:u∈S): C.Adj (x a) u ↔ C.Adj (x b) u := by
        have hum:code C x u∈m:=List.mem_map.mpr ⟨u,(hs u).mpr hu,rfl⟩
        have he:(code C x u).testBit i=(code C x u).testBit j:=by
          by_contra hne
          have h':m.any (fun a=>a.testBit i != a.testBit j)=true:=
            List.any_eq_true.mpr ⟨code C x u,hum,by simpa using hne⟩
          rw [hfalse] at h'
          contradiction
        change (code C x u).testBit a.val=(code C x u).testBit b.val at he
        rw [code_bit,code_bit] at he
        by_cases ha:C.Adj (x a) u <;> by_cases hb:C.Adj (x b) u <;> simp_all
      simp only [mem_filter]
      exact ⟨fun ⟨hu,ha⟩=>⟨hu,(hdif hu).mp ha⟩,fun ⟨hu,hb⟩=>⟨hu,(hdif hu).mpr hb⟩⟩
  obtain ⟨n,hgood⟩:=cover m hm9 hmask horder hcnt hd
  let gFun (i:Fin (9+k)):Fin 21 :=
    if h:i.val<9 then l[i.val]'(by omega) else x ⟨i.val-9,by omega⟩
  have gS (i:Fin (9+k)) (hi:i.val<9):gFun i∈S:=by
    simp only [gFun,dif_pos hi]
    exact (hs _).mp (List.getElem_mem _)
  have gN (i:Fin (9+k)) (hi:¬i.val<9):gFun i∉S:=by
    simp only [gFun,dif_neg hi]
    exact hx _
  have gi:Function.Injective gFun:=by
    intro i j he
    by_cases hi:i.val<9 <;> by_cases hj:j.val<9
    · simp only [gFun,dif_pos hi,dif_pos hj] at he
      exact Fin.ext (hn.getElem_inj_iff.mp he)
    · exact (gN j hj (he ▸ gS i hi)).elim
    · exact (gN i hi (he.symm ▸ gS j hj)).elim
    · simp only [gFun,dif_neg hi,dif_neg hj] at he
      have h:=congrArg Fin.val (x.injective he)
      apply Fin.ext
      change i.val-9=j.val-9 at h
      omega
  let g:Fin (9+k) ↪ Fin 21:=⟨gFun,gi⟩
  apply lift k m n hgood C g
  have symm (i j:Fin (9+k)):edge k m i j=edge k m j i:=by
    by_cases h:i=j
    · subst j;rfl
    · unfold edge;rw [min_comm,max_comm];simp [h,Ne.symm]
  suffices hh:∀ i j:Fin (9+k), i<j→C.Adj (g i) (g j)→edge k m i j=true by
    intro i j h
    rcases lt_trichotomy i j with hh0|rfl|hh0
    · exact hh i j hh0 h
    · exact (h.ne rfl).elim
    · rw [symm];exact hh j i hh0 h.symm
  intro i j hij hadj
  have hv:i.val<j.val:=hij
  simp only [edge,if_neg (ne_of_lt hij),min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
  by_cases hj:j.val<9
  · exact (hI (gS i (by omega)) (gS j hj) hadj.ne hadj).elim
  rw [if_neg hj]
  by_cases hi:i.val<9
  · rw [if_pos hi]
    have hiM:i.val < m.length:=by omega
    have hiL:i.val < l.length:=by omega
    rw [getElem!_pos m i.val hiM]
    have hml : m[i.val]'(hiM)=code C x (l[i.val]'(hiL)) := by simp [m]
    rw [hml]
    let j':Fin k:=⟨j.val-9,by omega⟩
    change (code C x l[i.val]).testBit j'.val=true
    rw [code_bit]
    apply decide_eq_true
    change C.Adj (gFun i) (gFun j) at hadj
    simp only [gFun,dif_pos hi,dif_neg hj] at hadj
    exact hadj.symm
  rw [if_neg hi]
  let a:Fin k:=⟨i.val-9,by omega⟩
  let b:Fin k:=⟨j.val-9,by omega⟩
  change C.Adj (gFun i) (gFun j) at hadj
  simp only [gFun,dif_neg hi,dif_neg hj] at hadj
  have h:=hchord a b hadj
  have ha:a.val=i.val-9:=rfl
  have hb:b.val=j.val-9:=rfl
  have ha1:a.val+1<k:=by omega
  simp only [Nat.mod_eq_of_lt ha1] at h
  rcases h with h|h
  · have he:j.val-i.val=1:=by omega
    simp [he]
  · have hbb:b.val+1=k:=by
      by_contra ht
      have hlt:b.val+1<k:=by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    rw [hbb,Nat.mod_self] at h
    have he:j.val-i.val=k-1:=by omega
    simp [he]

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def keyRows8 : List (List Nat×Nat) := [([85,85,85,170,170,41,74,146,164],4731212731356456),
([85,85,170,170,170,37,73,82,148],1425050989632838)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem keyCheck8 : certified 8 keyRows8 := by decide
def keyRows9 : List (List Nat×Nat) := [([85,149,165,169,170,298,330,338,340],3981680000272737)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem keyCheck9 : certified 9 keyRows9 := by decide
def keyRows10 : List (List Nat×Nat) := [([341,341,682,682,149,297,330,594,676],18512909166642528),
([341,341,341,682,169,298,586,658,676],3981645514781926),
([341,341,682,682,165,297,338,586,660],17355087920893250),
([341,341,682,682,169,293,338,586,660],3913748290221227),
([341,682,682,682,149,293,329,338,596],642466313681060),
([341,341,682,682,149,298,329,594,676],1555190629247250),
([341,341,682,682,165,298,329,594,660],13870972843329056),
([341,341,682,682,165,297,330,596,658],15028450491534914),
([341,341,682,682,165,298,329,596,658],3844410380004553),
([341,341,682,682,169,293,330,594,660],16191769295422752),
([341,341,682,682,165,297,330,594,660],20834038310929824),
([341,341,682,682,169,293,330,596,658],1624528684003594),
([341,341,682,682,149,297,338,586,676],1693866594056428)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem keyCheck10 : certified 10 keyRows10 := by decide
def keyRows11 : List (List Nat×Nat) := [([341,597,661,681,682,1194,1354,1362,1316],18655875777831942),
([341,661,677,682,1194,1322,1362,1364,585],19811497933187169),
([341,597,661,681,682,1322,1354,1362,1188],15169218114012323),
([597,661,677,682,1194,1354,1362,1364,297],12847356644506787),
([597,661,677,682,1194,1322,1362,1364,329],16333636350855174),
([341,597,677,681,682,1322,1354,1364,1170],20589987600215269),
([341,597,677,681,1194,1322,1354,1364,658],17490358017838210),
([341,661,677,681,1194,1322,1362,1364,586],10526228540306628),
([341,597,677,681,682,1322,1354,1362,1172],11682950207289408),
([341,661,677,681,1194,1322,1354,1364,594],14003700354367527),
([597,661,681,682,1194,1354,1362,1364,293],21745609755570240)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem keyCheck11 : certified 11 keyRows11 := by decide
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def cheapMasks (k d:Nat):List Nat := (masks k).filter (fun m=>decide (cost k m≤d))
def listed (k d:Nat) (rr:List (List Nat×Nat)):Prop :=
  (genOn k (cheapMasks k d) 9 d none []).all
    (fun l=>decide (l ∈ rr.map Prod.fst))=true
instance (k d:Nat) (rr:List (List Nat×Nat)):Decidable (listed k d rr):=by unfold listed;infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem complete8 : listed 8 4 keyRows8 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem complete9 : listed 9 0 keyRows9 := by decide
end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cost_mem_le_sum (k:Nat) (l:List Nat) (m:Nat) (hm:m∈l) :
    cost k m≤(l.map (cost k)).sum := by
  induction l with
  | nil=>simp at hm
  | cons a l ih=>
    simp only [List.mem_cons] at hm
    rcases hm with rfl|hm
    · simp
    · have h:=ih hm
      simp only [List.map_cons,List.sum_cons]
      omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cover_of_listed (k d:Nat) (hd:d=9*(k/2)-4*k)
    (rows:List (List Nat×Nat)) (hcert:certified k rows) (hall:listed k d rows)
    (m:List Nat) (hm9:m.length=9)
    (hm:∀ a∈m,maskOK k a=true) (hs:m.Pairwise (before k))
    (hr:∀ i<k,cnt m i=4) (hdis:distinctRows k m=true) :
    ∃ n,good k m n := by
  have hw:∀ a∈m,weight k a≤k/2 := by
    intro a ha
    have h:=hm a ha
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.2
  have htotal:=total_cost k m hm9 hw hr
  have hsum:d=(m.map (cost k)).sum:=hd.trans htotal.symm
  have hms:∀ a∈m,a∈cheapMasks k d := by
    intro a ha
    apply List.mem_filter.mpr
    have h:=hm a ha
    have hb:=h
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hb
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hb.1.1,h⟩,decide_eq_true ?_⟩
    rw [hsum];exact cost_mem_le_sum k m a ha
  have hgen:=genOn_complete k (cheapMasks k d) m [] none d hms hs (fun a ha=>rfl) hsum
    (by simpa using hr) (by simpa using hdis)
  simp only [List.nil_append,hm9] at hgen
  have hlisted:=List.all_eq_true.mp hall m hgen
  exact lookup_good k rows m hcert (of_decide_eq_true hlisted)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cover8 : ∀ m:List Nat,m.length=9→
      (∀ a∈m,maskOK 8 a=true)→m.Pairwise (before 8)→
      (∀ i<8,cnt m i=4)→distinctRows 8 m=true→∃ n,good 8 m n :=
  cover_of_listed 8 4 rfl keyRows8 keyCheck8 complete8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cover9 : ∀ m:List Nat,m.length=9→
      (∀ a∈m,maskOK 9 a=true)→m.Pairwise (before 9)→
      (∀ i<9,cnt m i=4)→distinctRows 9 m=true→∃ n,good 9 m n :=
  cover_of_listed 9 0 rfl keyRows9 keyCheck9 complete9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual8 (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin 8 ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i,C.Adj (x i) (x (i+1)))
    (hchord:∀ i j:Fin 8,C.Adj (x i) (x j)→(i.val+1)%8=j.val ∨ (j.val+1)%8=i.val) :
    TwoAttachment.target ⊑ Cᶜ :=
  actual_cycle 8 (by decide) C ht S hS hI hg x hx hc hedge hchord cover8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual9 (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin 9 ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i,C.Adj (x i) (x (i+1)))
    (hchord:∀ i j:Fin 9,C.Adj (x i) (x j)→(i.val+1)%9=j.val ∨ (j.val+1)%9=i.val) :
    TwoAttachment.target ⊑ Cᶜ :=
  actual_cycle 9 (by decide) C ht S hS hI hg x hx hc hedge hchord cover9

end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightForest
open NineStarMatching

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem exists_low {V:Type} [Fintype V] [Nonempty V] (G:SimpleGraph V) (h:G.IsAcyclic) :
    ∃ u:V, ∀ v w:V,G.Adj u v→G.Adj u w→v=w:=by
  classical
  obtain ⟨u,v,p,hp,hmax⟩:=SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hm (w:V) (hw:G.Adj u w):w∈p.support := by
    by_contra hn
    have hh:(p.cons hw.symm).IsPath:=hp.cons hn
    have hh2:=hmax w v _ hh
    simp at hh2
  exact ⟨u,fun a b ha hb=>(h.eq_snd_of_adj_start hp ha (hm a ha)).trans
    (h.eq_snd_of_adj_start hp hb (hm b hb)).symm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cycle_from_not_acyclic (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21))
    (h:¬(C.induce (T : Set (Fin 21))).IsAcyclic):
    ∃ k:Nat,3≤k ∧ k≤T.card ∧ ∃ x:Fin k ↪ Fin 21,
      (∀ i,x i∈T) ∧ ∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩):=by
  classical
  let G:=C.induce (T : Set (Fin 21))
  change ¬G.IsAcyclic at h
  unfold IsAcyclic at h
  push_neg at h
  obtain ⟨u,p,hp⟩:=h
  have hk:=hp.three_le_length
  let y:Fin p.length ↪ T := ⟨fun i=>p.getVert i.val,by
    intro a b he
    apply Fin.ext
    exact hp.getVert_injOn' (by change a.val≤p.length-1; have ha:=a.isLt;omega) (by change b.val≤p.length-1;have hb:=b.isLt;omega) he⟩
  have hle:=Fintype.card_le_of_injective y y.injective
  rw [Fintype.card_fin,Fintype.card_coe] at hle
  let x:Fin p.length ↪ Fin 21:=y.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨p.length,hk,hle,x,fun i=>(y i).property,?_⟩
  intro i
  have hh:=p.adj_getVert_succ i.isLt
  change G.Adj (p.getVert i.val) (p.getVert ((i.val+1)%p.length))
  by_cases hi:i.val+1<p.length
  · rwa [Nat.mod_eq_of_lt hi]
  · have he:i.val+1=p.length:=by omega
    rw [he,Nat.mod_self,p.getVert_zero]
    rw [he,p.getVert_length] at hh
    exact hh

end BEightForest
open Finset SimpleGraph
open scoped Classical
namespace BEightForest
open NineStarMatching

def core (k c:Nat) (i j:Fin k):Bool :=
  if i=j then false else
  let a:=(min i j).val
  let b:=(max i j).val
  c.testBit (a*(2*k-1-a)/2+b-a-1)

def raw (k c v:Nat) (i j:Fin k):Bool :=
  if i=j then false else
  let a:=(min i j).val
  let b:=(max i j).val
  if b=k-1 then decide (a=v)
  else c.testBit (a*(2*(k-1)-1-a)/2+b-a-1)

def branchNum {k:Nat} (ed:Fin k→Fin k→Bool):Nat :=
  ((univ : Finset (Fin k)).filter (fun i=>2≤((univ : Finset (Fin k)).filter (fun j=>ed i j=true)).card)).card

def perm (k n:Nat) (i:Fin k):Fin k :=
  ⟨(n/16^i.val%16)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def rawGood (k c v:Nat) (next:List Nat) (cc n:Nat):Prop :=
  k-4≤branchNum (raw k c v) →
    cc∈next ∧ Function.Injective (perm k n) ∧
      ∀ i j:Fin k,raw k c v (perm k n i) (perm k n j)=core k cc i j

instance (k c v:Nat) (next:List Nat) (cc n:Nat):Decidable (rawGood k c v next cc n):=by
  unfold rawGood
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem core_symm (k c:Nat) (i j:Fin k):core k c i j=core k c j i := by
  unfold core
  rw [min_comm,max_comm]
  by_cases h:i=j <;> simp [h,Ne.symm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_symm (k c v:Nat) (i j:Fin k):raw k c v i j=raw k c v j i := by
  unfold raw
  rw [min_comm,max_comm]
  by_cases h:i=j <;> simp [h,Ne.symm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_core (k c v:Nat) (i j:Fin k) :
    raw (k+1) c v (Fin.castAdd 1 i) (Fin.castAdd 1 j)=core k c i j := by
  unfold raw core
  by_cases h:i=j
  · subst j; simp
  · have hne:Fin.castAdd 1 i≠Fin.castAdd 1 j:=(Fin.castAdd_injective k 1).ne h
    rw [if_neg hne,if_neg h]
    have hm:(max (Fin.castAdd 1 i) (Fin.castAdd 1 j)).val<k:=by
      rcases le_total i j with h|h
      · rw [max_eq_right (show Fin.castAdd 1 i≤Fin.castAdd 1 j from h)];exact j.isLt
      · rw [max_eq_left (show Fin.castAdd 1 j≤Fin.castAdd 1 i from h)];exact i.isLt
    have hh:(max (Fin.castAdd 1 i) (Fin.castAdd 1 j)).val≠k+1-1:=by omega
    rw [if_neg hh]
    have hmin:(min (Fin.castAdd 1 i) (Fin.castAdd 1 j)).val=(min i j).val:=by
      rcases le_total i j with h|h
      · rw [min_eq_left h,min_eq_left (show Fin.castAdd 1 i≤Fin.castAdd 1 j from h)];rfl
      · rw [min_eq_right h,min_eq_right (show Fin.castAdd 1 j≤Fin.castAdd 1 i from h)];rfl
    have hmax:(max (Fin.castAdd 1 i) (Fin.castAdd 1 j)).val=(max i j).val:=by
      rcases le_total i j with h|h
      · rw [max_eq_right h,max_eq_right (show Fin.castAdd 1 i≤Fin.castAdd 1 j from h)];rfl
      · rw [max_eq_left h,max_eq_left (show Fin.castAdd 1 j≤Fin.castAdd 1 i from h)];rfl
    rw [hmin,hmax,show k+1-1=k by omega]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem raw_last (k c v:Nat) (i:Fin k):
    raw (k+1) c v (Fin.castAdd 1 i) ⟨k,by omega⟩=decide (i.val=v) := by
  unfold raw
  have hlt:Fin.castAdd 1 i < (⟨k,by omega⟩ : Fin (k+1)):=i.isLt
  simp [ne_of_lt hlt,min_eq_left hlt.le,max_eq_right hlt.le]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem branch_transport (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) {k:Nat}
    (x:Fin k ↪ Fin 21) (hT:univ.image x=T)
    (ed:Fin k→Fin k→Bool) (he:∀ i j,ed i j=true↔C.Adj (x i) (x j)):
    branchNum ed=(T.filter (branch C T)).card:=by
  classical
  have hmem (i:Fin k):x i∈T:=hT ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hsurj (u:Fin 21) (hu:u∈T):∃ i:Fin k,x i=u:=by
    rw [←hT] at hu
    obtain ⟨i,_,hi⟩:=mem_image.mp hu
    exact ⟨i,hi⟩
  have hrow (i:Fin k):
      ((univ : Finset (Fin k)).filter (fun j=>ed i j=true)).card=(T.filter (C.Adj (x i))).card:=by
    let D:=(univ : Finset (Fin k)).filter (fun j=>ed i j=true)
    have hD:D.image x=T.filter (C.Adj (x i)):=by
      ext u
      constructor
      · rintro hu
        obtain ⟨j,hj,rfl⟩:=mem_image.mp hu
        exact mem_filter.mpr ⟨hmem j,(he i j).mp (mem_filter.mp hj).2⟩
      · intro hu
        obtain ⟨j,rfl⟩:=hsurj u (mem_filter.mp hu).1
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(he i j).mpr (mem_filter.mp hu).2⟩,rfl⟩
    rw [←hD,card_image_of_injective _ x.injective]
  have hb (i:Fin k):branch C T (x i) ↔ 2≤(T.filter (C.Adj (x i))).card := by
    change branch C T (x i) ↔ 1<(T.filter (C.Adj (x i))).card
    rw [Finset.one_lt_card]
    constructor
    · rintro ⟨u,hu,v,hv,hn,ha,hb⟩
      exact ⟨u,mem_filter.mpr ⟨hu,ha⟩,v,mem_filter.mpr ⟨hv,hb⟩,hn⟩
    · rintro ⟨u,hu,v,hv,hn⟩
      exact ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,hn,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
  let B:=(univ : Finset (Fin k)).filter (fun i=>2≤((univ : Finset (Fin k)).filter (fun j=>ed i j=true)).card)
  have hB:B.image x=T.filter (branch C T):=by
    ext u
    constructor
    · intro hu
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
      exact mem_filter.mpr ⟨hmem i,(hb i).mpr (hrow i ▸ (mem_filter.mp hi).2)⟩
    · intro hu
      obtain ⟨i,rfl⟩:=hsurj u (mem_filter.mp hu).1
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(hrow i).symm ▸ (hb i).mp (mem_filter.mp hu).2⟩,rfl⟩
  unfold branchNum
  rw [←hB,card_image_of_injective _ x.injective]

end BEightForest
open Finset SimpleGraph
open scoped Classical
namespace BEightForest
open NineStarMatching

def NoCycle (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)):Prop :=
  ∀ k:Nat,3≤k→∀ x:Fin k ↪ Fin 21,(∀ i,x i∈T)→
      ¬∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem nocycle_acyclic (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (h:NoCycle C T):
    (C.induce (T : Set (Fin 21))).IsAcyclic := by
  by_contra hh
  obtain ⟨k,hk,_,x,hx,he⟩:=cycle_from_not_acyclic C T hh
  exact h k hk x hx he

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem nocycle_mono (C:SimpleGraph (Fin 21)) (T U:Finset (Fin 21)) (hU:U⊆T)
    (h:NoCycle C T):NoCycle C U := by
  intro k hk x hx
  exact h k hk x (fun i=>hU (hx i))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem low_on (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:0<T.card)
    (h:NoCycle C T):∃ v∈T,¬branch C T v := by
  classical
  obtain ⟨a,ha⟩:=card_pos.mp hT
  letI : Nonempty ↥T:=⟨⟨a,ha⟩⟩
  let G:=C.induce (T : Set (Fin 21))
  obtain ⟨v,hv⟩:=exists_low G (nocycle_acyclic C T h)
  refine ⟨v.val,v.property,?_⟩
  rintro ⟨u,hu,w,hw,hn,ha,hw'⟩
  have he: (⟨u,hu⟩:↥T)=⟨w,hw⟩ := hv ⟨u,hu⟩ ⟨w,hw⟩ ha hw'
  exact hn (congrArg Subtype.val he)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem erase_branch_budget (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (v:Fin 21)
    (hv:v∈T) (hlow:¬branch C T v):
    (T.filter (branch C T)).card≤((T.erase v).filter (branch C (T.erase v))).card+1 := by
  classical
  let U:=T.erase v
  let B:=T.filter (branch C T)
  let B':=U.filter (branch C U)
  have hsub:B'⊆B:=by
    intro a ha
    obtain ⟨hu,b,hb,c,hc,hn,hab,hac⟩:=mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_of_mem_erase hu,⟨b,mem_of_mem_erase hb,c,mem_of_mem_erase hc,hn,hab,hac⟩⟩
  have hAdj (u:Fin 21) (hu:u∈B\B'):C.Adj v u := by
    have huB:= (mem_sdiff.mp hu).1
    have huB' := (mem_sdiff.mp hu).2
    obtain ⟨huT,hbu⟩:=mem_filter.mp huB
    have hn:u≠v:=fun h=>hlow (h ▸ hbu)
    by_contra hh
    apply huB'
    obtain ⟨a,ha,b,hb,hab,hua,hub⟩:=hbu
    have ha':a≠v:=fun h=>hh ((h ▸ hua).symm)
    have hb':b≠v:=fun h=>hh ((h ▸ hub).symm)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,huT⟩,⟨a,mem_erase.mpr ⟨ha',ha⟩,b,mem_erase.mpr ⟨hb',hb⟩,hab,hua,hub⟩⟩
  have hD:(B\B').card≤1:=by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact no_branch C T v a b hlow ((mem_filter.mp (mem_sdiff.mp ha).1).1)
      ((mem_filter.mp (mem_sdiff.mp hb).1).1) (hAdj a ha) (hAdj b hb)
  rw [card_sdiff_of_subset hsub] at hD
  have hh:=card_le_card hsub
  change B.card≤B'.card+1
  omega

end BEightForest
open Finset SimpleGraph
open scoped Classical
namespace BEightForest
open NineStarMatching

def Normalized (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (k:Nat) (codes:List Nat):Prop :=
  ∃ c∈codes,∃ x:Fin k ↪ Fin 21,univ.image x=T ∧
      ∀ i j,core k c i j=true↔C.Adj (x i) (x j)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm_one (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=1):
    Normalized C T 1 [0] := by
  classical
  obtain ⟨a,ha⟩:=Finset.card_eq_one.mp hT
  subst T
  let x:Fin 1 ↪ Fin 21:=⟨fun _=>a,fun i j _=>Subsingleton.elim i j⟩
  refine ⟨0,by simp,x,?_,?_⟩
  · ext v
    simp [x,Function.Embedding.coeFn_mk]
    rfl
  · intro i j
    have h:i=j:=Subsingleton.elim _ _
    subst j
    simp [core,x]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm_step (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (k:Nat)
    (old next:List Nat) (hT:T.card=k+1) (hn:NoCycle C T)
    (hB:k+1-4≤(T.filter (branch C T)).card)
    (ih:∀ U:Finset (Fin 21),U.card=k→NoCycle C U→
      k-4≤(U.filter (branch C U)).card→Normalized C U k old)
    (htrans:∀ c∈old,∀ v:Fin (k+1), k+1-4≤branchNum (raw (k+1) c v.val)→
      ∃ cc∈next,∃ n,Function.Injective (perm (k+1) n) ∧
        ∀ i j,raw (k+1) c v.val (perm (k+1) n i) (perm (k+1) n j)=core (k+1) cc i j):
    Normalized C T (k+1) next := by
  classical
  obtain ⟨a,ha,hlow⟩:=low_on C T (by omega) hn
  let U:=T.erase a
  have hU:U.card=k:=by
    dsimp [U];rw [card_erase_of_mem ha,hT];omega
  have hsub:U⊆T:=erase_subset _ _
  have hBU:k-4≤(U.filter (branch C U)).card:=by
    have hh:=erase_branch_budget C T a ha hlow
    change (T.filter (branch C T)).card ≤ (U.filter (branch C U)).card+1 at hh
    omega
  obtain ⟨c,hc,x,hx,he⟩:=ih U hU (nocycle_mono C T U hsub hn) hBU
  have hxU (i:Fin k):x i∈U:=hx ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let f:Fin (k+1)→Fin 21:=Fin.addCases (m:=k) (n:=1) (motive:=fun _=>Fin 21) x (fun _=>a)
  have hleft (i:Fin k): f (Fin.castAdd 1 i)=x i:=Fin.addCases_left _
  have hright (i:Fin 1): f (Fin.natAdd k i)=a:=Fin.addCases_right _
  have hf:Function.Injective f:=by
    intro i j
    refine Fin.addCases (m:=k) (n:=1) (motive:=fun i=>f i=f j→i=j) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>f (Fin.castAdd 1 i)=f j→Fin.castAdd 1 i=j) ?_ ?_ j
      · intro j h;rw [hleft,hleft] at h;exact congrArg (Fin.castAdd 1) (x.injective h)
      · intro j h;rw [hleft,hright] at h;exact ((mem_erase.mp (hxU i)).1 h).elim
    · intro i
      refine Fin.addCases (motive:=fun j=>f (Fin.natAdd k i)=f j→Fin.natAdd k i=j) ?_ ?_ j
      · intro j h;rw [hright,hleft] at h;exact ((mem_erase.mp (hxU j)).1 h.symm).elim
      · intro j _;exact congrArg (Fin.natAdd k) (Subsingleton.elim _ _)
  let y:Fin (k+1) ↪ Fin 21:=⟨f,hf⟩
  have hy:univ.image y=T:=by
    ext u
    constructor
    · intro hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      change f i∈T
      refine Fin.addCases (motive:=fun i=>f i∈T) ?_ ?_ i
      · intro i;rw [hleft];exact hsub (hxU i)
      · intro i;simpa only [hright] using ha
    · intro hu
      by_cases h:u=a
      · subst u;exact mem_image.mpr ⟨Fin.natAdd k (0:Fin 1),mem_univ _,hright 0⟩
      · have huU:u∈U:=mem_erase.mpr ⟨h,hu⟩
        rw [←hx] at huU
        obtain ⟨i,_,hi⟩:=mem_image.mp huU
        exact mem_image.mpr ⟨Fin.castAdd 1 i,mem_univ _,(hleft i).trans hi⟩
  have hAdj:∃ v:Fin (k+1),∀ i:Fin k,C.Adj (x i) a ↔ i.val=v.val := by
    by_cases hex:∃ i:Fin k,C.Adj (x i) a
    · obtain ⟨j,hj⟩:=hex
      refine ⟨Fin.castAdd 1 j,fun i=>⟨?_,?_⟩⟩
      · intro hi
        have hEq:=no_branch C T a (x i) (x j) hlow (hsub (hxU i)) (hsub (hxU j)) hi.symm hj.symm
        exact congrArg Fin.val (x.injective hEq)
      · intro h
        have hij:i=j:=Fin.ext h
        simpa only [hij] using hj
    · refine ⟨⟨k,by omega⟩,fun i=>⟨?_,?_⟩⟩
      · intro hi;exact (hex ⟨i,hi⟩).elim
      · intro h;exact (i.isLt.ne h).elim
  obtain ⟨v,hv⟩:=hAdj
  have hedge:∀ i j,raw (k+1) c v.val i j=true↔C.Adj (y i) (y j):=by
    intro i j
    change raw (k+1) c v.val i j=true↔C.Adj (f i) (f j)
    refine Fin.addCases (motive:=fun i=>raw (k+1) c v.val i j=true↔C.Adj (f i) (f j)) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>raw (k+1) c v.val (Fin.castAdd 1 i) j=true↔C.Adj (f (Fin.castAdd 1 i)) (f j)) ?_ ?_ j
      · intro j;rw [raw_core,hleft,hleft];exact he i j
      · intro j
        have hj:Fin.natAdd k j=(⟨k,by omega⟩:Fin (k+1)):=by ext; simp
        rw [hleft,hright,hj,raw_last,decide_eq_true_eq];exact (hv i).symm
    · intro i
      refine Fin.addCases (motive:=fun j=>raw (k+1) c v.val (Fin.natAdd k i) j=true↔C.Adj (f (Fin.natAdd k i)) (f j)) ?_ ?_ j
      · intro j
        have hi:Fin.natAdd k i=(⟨k,by omega⟩:Fin (k+1)):=by ext; simp
        rw [raw_symm,hright,hleft,hi,raw_last,decide_eq_true_eq,adj_comm];exact (hv j).symm
      · intro j
        have hij:i=j:=Subsingleton.elim _ _
        subst j
        simp [raw]
  have hb: k+1-4≤branchNum (raw (k+1) c v.val):=by
    rw [branch_transport C T y hy _ hedge];exact hB
  obtain ⟨cc,hcc,n,hinj,hnew⟩:=htrans c hc v hb
  let z:Fin (k+1) ↪ Fin 21:=⟨y ∘ perm (k+1) n,y.injective.comp hinj⟩
  refine ⟨cc,hcc,z,?_,?_⟩
  · rw [←hy]
    ext w
    constructor
    · intro hw
      obtain ⟨i,_,rfl⟩:=mem_image.mp hw
      exact mem_image.mpr ⟨perm (k+1) n i,mem_univ _,rfl⟩
    · intro hw
      obtain ⟨i,_,rfl⟩:=mem_image.mp hw
      obtain ⟨j,hj⟩:=Finite.surjective_of_injective hinj i
      exact mem_image.mpr ⟨j,mem_univ _,congrArg y hj⟩
  · intro i j
    rw [←hnew]
    exact hedge _ _
end BEightForest
namespace BEightForest
def cores7 : List Nat := [202, 218, 250, 498, 2323, 2355, 2388, 2416, 2417, 2420, 2856, 2858, 6820, 6824]
def cores8 : List Nat := [5670976, 13176896, 15273984, 15274048, 24152128, 50628672, 54536256, 55644224, 55705600, 55709696, 55709760, 59314240, 77891648, 87049248, 92868608, 92868672, 147394624, 176459840, 184846400, 218400768, 218400832]
def cores9 : List Nat := [223617152, 1418215552, 1451769856, 1451769984, 1728323712, 1883512960, 3892355200, 3909632128, 3910139904, 3910156288, 3910156416, 4035461248, 5016522816, 6182944768, 6182944896, 11350327424, 11547197568, 13694673024, 17553432704, 19940261888, 19940262016, 21779058752, 22284607488, 22284607616, 35777953920, 36914348160, 37182775424, 45636259968, 56373678144]
def cores10 : List Nat := [40074510592, 113955111168, 114491981824, 114491982080, 123214004480, 128918257920, 331518853248, 705517617408, 706054488320, 743029506304, 743302037760, 743306166272, 743306231808, 743306232064, 747462787328, 884901740544, 884901740800, 1331509133568, 1421772652800, 1468948054272, 2286802714752, 2568459681792, 2568459682048, 4589311033600, 5653319975168, 5798240469248, 6752831570176, 8840722546944, 8987357544448, 8987357544704, 11005351444608, 11150878081024, 11150878081280, 11295798608000, 17706141155584, 17776938909952, 17785528811776, 18770150097152, 18778739998976, 18850646081792, 18979495100672, 23381819269184]
def cores11 : List Nat := [3475786301952, 41027708912128, 41036298846208, 41036298846720, 41313307329024, 41507654599168, 54576157884672, 81957656592896, 117235427967488, 117239756096000, 117239789387776, 117239789649920, 117239789650432, 117375047565824, 126171140587520, 126171140588032, 189941724480000, 196127567905280, 198737817371136, 339475305725952, 339475305726464, 573430764274176, 722724918133248, 722999796039680, 722999796040192, 1206989980172800, 1215786073063936, 1285742500512256, 1286017378288128, 1289452806799872, 1421394202132992, 2257894380732672, 2331540721828096, 2341685979906048, 2341685979906560, 2556090201997568, 4549300260700672, 5639980345197056, 5920338084954624, 5929391603351680, 6765880251908608, 9010816707854848, 9052899888070656, 9052899888071168, 11260399773090048, 11269479879278592, 11269479879279104, 11549837619167488, 18055426218394112, 18059891893862912, 18060166771638784, 18166818854208000, 18307281464656384, 19146106302890496, 19146381180666368, 19286001432199680, 19299315558154368, 19426464042648064]
def cores12 : List Nat := [2433305803228160, 7118272907445248, 7118410346397696, 7118410346398720, 7127240664417280, 7133648755622912, 7973864550433280, 11981532961440768, 81681636630463488, 82244775495074304, 84042270783308800, 84042339769648128, 84042340037033984, 84042340038082560, 84042340038083584, 84046703456420864, 84609653409841152, 84609653409842176, 93194622885430272, 93603658525049856, 93757572838327296, 111771971347808256, 111771971347809280, 149235768479974400, 165104899679323136, 167849280702251008, 167849280702252032, 235359294647698432, 312182146108490752, 327227871880807424, 327236667973305344, 599849572306781184, 618426920769683968, 1155790147758326784, 2317761732573922304, 2318324682526819328, 2327318687642551296, 2327327483735049216, 2469143592997749760, 2469152389090247680, 2604268065835451392, 2613270867043681280, 2631535949875642624, 2891935492033741824, 2901492447102370816, 4614273375513346560, 4621344824417845760, 4624167691740512256, 4624167691740513280, 4774995398303940608, 4774995398303941632, 5198341451200856576, 9230780580831953920, 11532083689220473856, 12106292083296568320, 12142285416736882944, 13837926698433643520, 18449181845741896704, 18454152617686728704, 18454152617686729728, 23058545137198301696, 23061298735288418304, 23061298735288419328, 23635507129365037568, 36900606420326548480, 36900890077012427776, 36900898873104925696, 36914480032073909248, 36975160987957068800, 36975169784049566720, 37186842256413557760, 37187396410273956864, 37201021554036703488, 37218473002592764160, 37475063836472247296, 39201909528715068416, 39201918324807566336, 39487896342732473344, 39523889676172787968, 39776117922791162880]
end BEightForest
namespace BEightForest
def cores1 : List Nat := [0]
def cores2 : List Nat := [0, 1]
def cores3 : List Nat := [0, 4, 6]
def cores4 : List Nat := [0, 12, 32, 44, 48, 52]
def cores5 : List Nat := [200, 424, 704, 712, 768, 832, 840]
def cores6 : List Nat := [5392, 6800, 13568, 13584, 17040, 21776, 22528, 22784, 22800, 25232]
end BEightForest
namespace BEightForest
def transitions2 : Fin 1 → Fin 2 → Nat×Nat := ![![(1, 16),(0, 16)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row2_0 : ∀ v:Fin 2, rawGood 2 0 v.val cores2 (transitions2 0 v).1 (transitions2 0 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all2 (i:Fin 1) (v:Fin 2):rawGood 2 (cores1[i.val]!) v.val cores2 (transitions2 i v).1 (transitions2 i v).2 := by
  fin_cases i
  · exact row2_0 v
end BEightForest
namespace BEightForest
def transitions3 : Fin 2 → Fin 3 → Nat×Nat := ![![(4, 513),(4, 528),(0, 528)],
![(6, 33),(6, 288),(4, 258)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row3_0 : ∀ v:Fin 3, rawGood 3 0 v.val cores3 (transitions3 0 v).1 (transitions3 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row3_1 : ∀ v:Fin 3, rawGood 3 1 v.val cores3 (transitions3 1 v).1 (transitions3 1 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all3 (i:Fin 2) (v:Fin 3):rawGood 3 (cores2[i.val]!) v.val cores3 (transitions3 i v).1 (transitions3 i v).2 := by
  fin_cases i
  · exact row3_0 v
  · exact row3_1 v
end BEightForest
namespace BEightForest
def transitions4 : Fin 3 → Fin 4 → Nat×Nat := ![![(32, 12321),(32, 12576),(32, 12816),(0, 12816)],
![(12, 12816),(48, 4896),(48, 8976),(32, 8496)],
![(44, 8241),(44, 8496),(52, 8976),(48, 8451)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row4_0 : ∀ v:Fin 4, rawGood 4 0 v.val cores4 (transitions4 0 v).1 (transitions4 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row4_1 : ∀ v:Fin 4, rawGood 4 4 v.val cores4 (transitions4 1 v).1 (transitions4 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row4_2 : ∀ v:Fin 4, rawGood 4 6 v.val cores4 (transitions4 2 v).1 (transitions4 2 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all4 (i:Fin 3) (v:Fin 4):rawGood 4 (cores3[i.val]!) v.val cores4 (transitions4 i v).1 (transitions4 i v).2 := by
  fin_cases i
  · exact row4_0 v
  · exact row4_1 v
  · exact row4_2 v
end BEightForest
namespace BEightForest
def transitions5 : Fin 6 → Fin 5 → Nat×Nat := ![![(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(200, 8515),(200, 77890),(200, 143425),(200, 205120),(0, 0)],
![(0, 0),(0, 0),(768, 148240),(768, 213520),(0, 0)],
![(424, 131905),(424, 201280),(712, 143425),(712, 205120),(704, 205060)],
![(200, 213025),(704, 201760),(704, 205840),(832, 213520),(768, 205120)],
![(712, 197665),(712, 201760),(712, 205840),(840, 213520),(832, 205060)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row5_0 : ∀ v:Fin 5, rawGood 5 0 v.val cores5 (transitions5 0 v).1 (transitions5 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row5_1 : ∀ v:Fin 5, rawGood 5 12 v.val cores5 (transitions5 1 v).1 (transitions5 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row5_2 : ∀ v:Fin 5, rawGood 5 32 v.val cores5 (transitions5 2 v).1 (transitions5 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row5_3 : ∀ v:Fin 5, rawGood 5 44 v.val cores5 (transitions5 3 v).1 (transitions5 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row5_4 : ∀ v:Fin 5, rawGood 5 48 v.val cores5 (transitions5 4 v).1 (transitions5 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row5_5 : ∀ v:Fin 5, rawGood 5 52 v.val cores5 (transitions5 5 v).1 (transitions5 5 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all5 (i:Fin 6) (v:Fin 5):rawGood 5 (cores4[i.val]!) v.val cores5 (transitions5 i v).1 (transitions5 i v).2 := by
  fin_cases i
  · exact row5_0 v
  · exact row5_1 v
  · exact row5_2 v
  · exact row5_3 v
  · exact row5_4 v
  · exact row5_5 v
end BEightForest
namespace BEightForest
def transitions6 : Fin 7 → Fin 6 → Nat×Nat := ![![(17040, 4207185),(17040, 4272720),(5392, 4346640),(5392, 4411920),(0, 0),(0, 0)],
![(6800, 3162705),(6800, 4272720),(25232, 2371845),(13584, 3416145),(13584, 4399440),(13568, 4399365)],
![(17040, 4411425),(13568, 3228960),(13568, 4338960),(22784, 3413280),(22784, 4400400),(22528, 4399440)],
![(25232, 4392225),(25232, 4396320),(13584, 4338960),(21776, 4411920),(22800, 4400400),(22784, 4399365)],
![(0, 0),(0, 0),(22528, 4346640),(22528, 4411920),(0, 0),(0, 0)],
![(0, 0),(22784, 4281120),(22784, 4346640),(22784, 4411920),(0, 0),(0, 0)],
![(22800, 4215585),(22800, 4281120),(22800, 4346640),(22800, 4411920),(0, 0),(0, 0)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_0 : ∀ v:Fin 6, rawGood 6 200 v.val cores6 (transitions6 0 v).1 (transitions6 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_1 : ∀ v:Fin 6, rawGood 6 424 v.val cores6 (transitions6 1 v).1 (transitions6 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_2 : ∀ v:Fin 6, rawGood 6 704 v.val cores6 (transitions6 2 v).1 (transitions6 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_3 : ∀ v:Fin 6, rawGood 6 712 v.val cores6 (transitions6 3 v).1 (transitions6 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_4 : ∀ v:Fin 6, rawGood 6 768 v.val cores6 (transitions6 4 v).1 (transitions6 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_5 : ∀ v:Fin 6, rawGood 6 832 v.val cores6 (transitions6 5 v).1 (transitions6 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row6_6 : ∀ v:Fin 6, rawGood 6 840 v.val cores6 (transitions6 6 v).1 (transitions6 6 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all6 (i:Fin 7) (v:Fin 6):rawGood 6 (cores5[i.val]!) v.val cores6 (transitions6 i v).1 (transitions6 i v).2 := by
  fin_cases i
  · exact row6_0 v
  · exact row6_1 v
  · exact row6_2 v
  · exact row6_3 v
  · exact row6_4 v
  · exact row6_5 v
  · exact row6_6 v
end BEightForest
namespace BEightForest
def transitions7 : Fin 10 → Fin 7 → Nat×Nat := ![![(2416, 52827396),(2416, 52823316),(2416, 17183781),(2416, 17179701),(0, 0),(0, 0),(0, 0)],
![(6824, 102052416),(6824, 100934481),(2858, 101909826),(2858, 100799571),(2420, 101724756),(2420, 100737861),(2388, 101724756)],
![(2856, 34824276),(2388, 6443841),(2388, 6374226),(2323, 6427971),(218, 6427476),(218, 6366021),(202, 100799316)],
![(2858, 19095621),(2858, 2318661),(2420, 17183781),(2417, 17179701),(498, 102826836),(250, 101720901),(218, 101720901)],
![(2856, 102052416),(2856, 100938321),(2416, 103875906),(2416, 102827331),(0, 0),(0, 0),(0, 0)],
![(2417, 52518996),(2417, 52453716),(2417, 16998981),(2417, 16933701),(0, 0),(0, 0),(0, 0)],
![(0, 0),(0, 0),(202, 17184066),(202, 17179731),(0, 0),(0, 0),(0, 0)],
![(0, 0),(2323, 2503701),(2323, 1455141),(218, 2188341),(0, 0),(0, 0),(0, 0)],
![(2355, 35009541),(2355, 33960981),(2355, 17183781),(250, 34628661),(0, 0),(0, 0),(0, 0)],
![(6820, 102847536),(2858, 6562581),(2858, 6493221),(2417, 102765651),(2417, 101720916),(2355, 100799541),(2323, 100799541)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_0 : ∀ v:Fin 7, rawGood 7 5392 v.val cores7 (transitions7 0 v).1 (transitions7 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_1 : ∀ v:Fin 7, rawGood 7 6800 v.val cores7 (transitions7 1 v).1 (transitions7 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_2 : ∀ v:Fin 7, rawGood 7 13568 v.val cores7 (transitions7 2 v).1 (transitions7 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_3 : ∀ v:Fin 7, rawGood 7 13584 v.val cores7 (transitions7 3 v).1 (transitions7 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_4 : ∀ v:Fin 7, rawGood 7 17040 v.val cores7 (transitions7 4 v).1 (transitions7 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_5 : ∀ v:Fin 7, rawGood 7 21776 v.val cores7 (transitions7 5 v).1 (transitions7 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_6 : ∀ v:Fin 7, rawGood 7 22528 v.val cores7 (transitions7 6 v).1 (transitions7 6 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_7 : ∀ v:Fin 7, rawGood 7 22784 v.val cores7 (transitions7 7 v).1 (transitions7 7 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_8 : ∀ v:Fin 7, rawGood 7 22800 v.val cores7 (transitions7 8 v).1 (transitions7 8 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row7_9 : ∀ v:Fin 7, rawGood 7 25232 v.val cores7 (transitions7 9 v).1 (transitions7 9 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all7 (i:Fin 10) (v:Fin 7):rawGood 7 (cores6[i.val]!) v.val cores7 (transitions7 i v).1 (transitions7 i v).2 := by
  fin_cases i
  · exact row7_0 v
  · exact row7_1 v
  · exact row7_2 v
  · exact row7_3 v
  · exact row7_4 v
  · exact row7_5 v
  · exact row7_6 v
  · exact row7_7 v
  · exact row7_8 v
  · exact row7_9 v
end BEightForest
namespace BEightForest
def transitions8 : Fin 14 → Fin 8 → Nat×Nat := ![![(0, 0),(0, 0),(0, 0),(55705600, 51541093),(55705600, 335704933),(0, 0),(0, 0),(0, 0)],
![(0, 0),(0, 0),(0, 0),(55709696, 51541318),(92868608, 21132118),(92868608, 22180678),(0, 0),(0, 0)],
![(0, 0),(0, 0),(0, 0),(55709760, 51541588),(92868672, 21132133),(92868672, 22180708),(92868672, 23229268),(0, 0)],
![(0, 0),(0, 0),(0, 0),(59314240, 20083813),(59314240, 21132133),(59314240, 273839683),(59314240, 274888003),(0, 0)],
![(0, 0),(0, 0),(0, 0),(92868608, 51529558),(92868608, 69285718),(218400768, 34960438),(0, 0),(0, 0)],
![(0, 0),(0, 0),(0, 0),(92868672, 51529573),(92868672, 69285733),(218400832, 34960438),(218400832, 35025973),(0, 0)],
![(55709696, 19089238),(55709696, 271734598),(92868608, 538133878),(92868608, 822236278),(15273984, 69285718),(15273984, 355477318),(54536256, 271742548),(55705600, 271733878)],
![(0, 0),(0, 0),(0, 0),(13176896, 20083813),(13176896, 37843813),(50628672, 542197603),(50628672, 543246163),(0, 0)],
![(0, 0),(0, 0),(0, 0),(147394624, 20083813),(176459840, 19166053),(184846400, 273823588),(184846400, 274872148),(0, 0)],
![(55709760, 19089253),(55644224, 271738228),(59314240, 34817893),(147394624, 51529573),(15274048, 69285733),(77891648, 22165318),(77891648, 23213893),(55709696, 19088983)],
![(0, 0),(0, 0),(13176896, 553936243),(13176896, 822371698),(0, 0),(54536256, 85209718),(54536256, 369373813),(0, 0)],
![(92868672, 19150198),(59314240, 270808693),(147394624, 538203763),(24152128, 20072278),(184846400, 68302198),(77891648, 86066038),(87049248, 19285813),(92868608, 19150183)],
![(176459840, 52515958),(176459840, 320889973),(176459840, 588277108),(218400832, 839935303),(87049248, 873473623),(87049248, 891295303),(87049248, 908133703),(218400768, 839935303)],
![(15274048, 19088758),(15274048, 270808693),(24152128, 553924183),(77891648, 806626663),(77891648, 1090725463),(5670976, 86185078),(5670976, 371458933),(15273984, 270808663)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_0 : ∀ v:Fin 8, rawGood 8 202 v.val cores8 (transitions8 0 v).1 (transitions8 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_1 : ∀ v:Fin 8, rawGood 8 218 v.val cores8 (transitions8 1 v).1 (transitions8 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_2 : ∀ v:Fin 8, rawGood 8 250 v.val cores8 (transitions8 2 v).1 (transitions8 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_3 : ∀ v:Fin 8, rawGood 8 498 v.val cores8 (transitions8 3 v).1 (transitions8 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_4 : ∀ v:Fin 8, rawGood 8 2323 v.val cores8 (transitions8 4 v).1 (transitions8 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_5 : ∀ v:Fin 8, rawGood 8 2355 v.val cores8 (transitions8 5 v).1 (transitions8 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_6 : ∀ v:Fin 8, rawGood 8 2388 v.val cores8 (transitions8 6 v).1 (transitions8 6 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_7 : ∀ v:Fin 8, rawGood 8 2416 v.val cores8 (transitions8 7 v).1 (transitions8 7 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_8 : ∀ v:Fin 8, rawGood 8 2417 v.val cores8 (transitions8 8 v).1 (transitions8 8 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_9 : ∀ v:Fin 8, rawGood 8 2420 v.val cores8 (transitions8 9 v).1 (transitions8 9 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_10 : ∀ v:Fin 8, rawGood 8 2856 v.val cores8 (transitions8 10 v).1 (transitions8 10 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_11 : ∀ v:Fin 8, rawGood 8 2858 v.val cores8 (transitions8 11 v).1 (transitions8 11 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_12 : ∀ v:Fin 8, rawGood 8 6820 v.val cores8 (transitions8 12 v).1 (transitions8 12 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row8_13 : ∀ v:Fin 8, rawGood 8 6824 v.val cores8 (transitions8 13 v).1 (transitions8 13 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all8 (i:Fin 14) (v:Fin 8):rawGood 8 (cores7[i.val]!) v.val cores8 (transitions8 i v).1 (transitions8 i v).2 := by
  fin_cases i
  · exact row8_0 v
  · exact row8_1 v
  · exact row8_2 v
  · exact row8_3 v
  · exact row8_4 v
  · exact row8_5 v
  · exact row8_6 v
  · exact row8_7 v
  · exact row8_8 v
  · exact row8_9 v
  · exact row8_10 v
  · exact row8_11 v
  · exact row8_12 v
  · exact row8_13 v
end BEightForest
namespace BEightForest
def transitions9 : Fin 21 → Fin 9 → Nat×Nat := ![![(223617152, 25839367041),(223617152, 30420525696),(17553432704, 10322399256),(17553432704, 14870003976),(1728323712, 18910359576),(1728323712, 23457964296),(1451769984, 27721347201),(1451769984, 31763669376),(1451769856, 31763669256)],
![(1883512960, 27229716786),(1883512960, 27230765106),(1418215552, 31447089936),(1418215552, 31731253776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(3892355200, 31763693601),(1451769856, 26125748256),(1451769856, 30690129936),(19940261888, 14617481856),(19940261888, 19163062656),(6182944768, 23458947456),(3910156288, 27736152096),(3910156288, 31763671056),(3910139904, 31763669376)],
![(17553432704, 31680903201),(17553432704, 31697680416),(1451769984, 30690129936),(35777953920, 30975272976),(11350327424, 31244625936),(4035461248, 31512012816),(3909632128, 31763694096),(3910156416, 31763671056),(3910156288, 31763669256)],
![(5016522816, 31759546401),(1728323712, 31430232096),(1728323712, 31714457616),(37182775424, 30960521856),(37182775424, 31244624256),(4035461248, 23457960066),(4035461248, 27737137281),(6182944896, 31763669376),(6182944768, 31763669256)],
![(1883512960, 17286242691),(1883512960, 21865312386),(1883512960, 26428649601),(1883512960, 30976254336),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(3892355200, 25844593281),(3892355200, 30423659136),(1418215552, 10575155331),(1418215552, 14870122626),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11350327424, 27653407026),(11350327424, 27670183986),(11350327424, 31714476816),(11350327424, 31731253776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(0, 0),(3910139904, 26381484816),(3910139904, 30960550416),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(19940261888, 31697699616),(19940261888, 31714476816),(3910156288, 30960550416),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19940262016, 31680922401),(19940262016, 31697699616),(19940262016, 31714476816),(3910156416, 30960550416),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(13694673024, 31759565601),(13694673024, 31760614176),(11547197568, 31761662736),(4035461248, 31731253776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(21779058752, 31759546401),(17553432704, 30421693056),(1728323712, 30706717056),(37182775424, 14870126856),(13694673024, 31244624256),(35777953920, 23458943106),(11350327424, 27736154241),(19940262016, 31763669376),(19940261888, 31763669256)],
![(21779058752, 30153257496),(5016522816, 31696695936),(5016522816, 31714455936),(45636259968, 14852424216),(36914348160, 19165024386),(36914348160, 23458947201),(11547197568, 27737137536),(22284607616, 31763669256),(22284607488, 31763669256)],
![(0, 0),(22284607488, 31760614176),(19940261888, 30692096016),(6182944768, 31731253776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(22284607616, 31759565601),(22284607616, 31760614176),(19940262016, 30692096016),(6182944896, 31731253776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(37182775424, 27733033746),(37182775424, 27734082306),(36914348160, 31761662736),(35777953920, 31731253776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(45636259968, 31763497761),(45636259968, 31763563296),(36914348160, 31713474576),(36914348160, 31731230736),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(45636259968, 27716298801),(45636259968, 31760594976),(37182775424, 27686942721),(37182775424, 31731230736),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(22284607488, 30421693056),(22284607488, 30706839936),(22284607488, 30976254336),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(56373678144, 31763497761),(22284607616, 30421693056),(22284607616, 30706839936),(22284607616, 30976254336),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_0 : ∀ v:Fin 9, rawGood 9 5670976 v.val cores9 (transitions9 0 v).1 (transitions9 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_1 : ∀ v:Fin 9, rawGood 9 13176896 v.val cores9 (transitions9 1 v).1 (transitions9 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_2 : ∀ v:Fin 9, rawGood 9 15273984 v.val cores9 (transitions9 2 v).1 (transitions9 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_3 : ∀ v:Fin 9, rawGood 9 15274048 v.val cores9 (transitions9 3 v).1 (transitions9 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_4 : ∀ v:Fin 9, rawGood 9 24152128 v.val cores9 (transitions9 4 v).1 (transitions9 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_5 : ∀ v:Fin 9, rawGood 9 50628672 v.val cores9 (transitions9 5 v).1 (transitions9 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_6 : ∀ v:Fin 9, rawGood 9 54536256 v.val cores9 (transitions9 6 v).1 (transitions9 6 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_7 : ∀ v:Fin 9, rawGood 9 55644224 v.val cores9 (transitions9 7 v).1 (transitions9 7 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_8 : ∀ v:Fin 9, rawGood 9 55705600 v.val cores9 (transitions9 8 v).1 (transitions9 8 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_9 : ∀ v:Fin 9, rawGood 9 55709696 v.val cores9 (transitions9 9 v).1 (transitions9 9 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_10 : ∀ v:Fin 9, rawGood 9 55709760 v.val cores9 (transitions9 10 v).1 (transitions9 10 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_11 : ∀ v:Fin 9, rawGood 9 59314240 v.val cores9 (transitions9 11 v).1 (transitions9 11 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_12 : ∀ v:Fin 9, rawGood 9 77891648 v.val cores9 (transitions9 12 v).1 (transitions9 12 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_13 : ∀ v:Fin 9, rawGood 9 87049248 v.val cores9 (transitions9 13 v).1 (transitions9 13 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_14 : ∀ v:Fin 9, rawGood 9 92868608 v.val cores9 (transitions9 14 v).1 (transitions9 14 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_15 : ∀ v:Fin 9, rawGood 9 92868672 v.val cores9 (transitions9 15 v).1 (transitions9 15 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_16 : ∀ v:Fin 9, rawGood 9 147394624 v.val cores9 (transitions9 16 v).1 (transitions9 16 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_17 : ∀ v:Fin 9, rawGood 9 176459840 v.val cores9 (transitions9 17 v).1 (transitions9 17 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_18 : ∀ v:Fin 9, rawGood 9 184846400 v.val cores9 (transitions9 18 v).1 (transitions9 18 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_19 : ∀ v:Fin 9, rawGood 9 218400768 v.val cores9 (transitions9 19 v).1 (transitions9 19 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row9_20 : ∀ v:Fin 9, rawGood 9 218400832 v.val cores9 (transitions9 20 v).1 (transitions9 20 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all9 (i:Fin 21) (v:Fin 9):rawGood 9 (cores8[i.val]!) v.val cores9 (transitions9 i v).1 (transitions9 i v).2 := by
  fin_cases i
  · exact row9_0 v
  · exact row9_1 v
  · exact row9_2 v
  · exact row9_3 v
  · exact row9_4 v
  · exact row9_5 v
  · exact row9_6 v
  · exact row9_7 v
  · exact row9_8 v
  · exact row9_9 v
  · exact row9_10 v
  · exact row9_11 v
  · exact row9_12 v
  · exact row9_13 v
  · exact row9_14 v
  · exact row9_15 v
  · exact row9_16 v
  · exact row9_17 v
  · exact row9_18 v
  · exact row9_19 v
  · exact row9_20 v
end BEightForest
namespace BEightForest
def transitions10 : Fin 29 → Fin 10 → Nat×Nat := ![![(40074510592, 482418656145),(40074510592, 555717259920),(8840722546944, 169723781145),(8840722546944, 242470768905),(706054488320, 311169536265),(123214004480, 375912673305),(123214004480, 448642949385),(114491982080, 516843253905),(114491982080, 581519483280),(114491981824, 581519483145)],
![(705517617408, 508959166770),(705517617408, 508975943730),(113955111168, 576137302800),(113955111168, 580716368400),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(743029506304, 581519511585),(114491981824, 486730647840),(114491981824, 560029186320),(8987357544448, 238459163280),(8987357544448, 311220838800),(884901740544, 375866528400),(884901740544, 448628203920),(743306231808, 516842330400),(743306231808, 581519485200),(743306166272, 581519483280)],
![(8840722546944, 579926767905),(8840722546944, 580195203360),(114491982080, 560029186320),(17706141155584, 564608248080),(4589311033600, 568920844560),(1421772652800, 573213780240),(747462787328, 577477224720),(743302037760, 581519512080),(743306232064, 581519485200),(743306231808, 581519483145)],
![(2286802714752, 581436717345),(706054488320, 575917013280),(123214004480, 580447910160),(18778739998976, 564374278800),(17785528811776, 568920842640),(1468948054272, 573213778320),(1421772652800, 448628199570),(747462787328, 517094973585),(884901740800, 581519483280),(884901740544, 581519483145)],
![(705517617408, 482739499665),(705517617408, 555752895120),(128918257920, 581202907920),(128918257920, 581487071760),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(743029506304, 482722787985),(743029506304, 555752895120),(113955111168, 173783912595),(113955111168, 242503389330),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(4589311033600, 515501297970),(4589311033600, 515769733170),(4589311033600, 580463661840),(4589311033600, 580732097040),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(0, 0),(743306166272, 491312747280),(743306166272, 564342854160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(8987357544448, 580195226400),(8987357544448, 580463661840),(743306231808, 564342854160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(8987357544704, 579926790945),(8987357544704, 580195226400),(8987357544704, 580463661840),(743306232064, 564342854160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(1468948054272, 517012230930),(1468948054272, 517029008130),(1331509133568, 581470294800),(747462787328, 580732097040),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2286802714752, 575617057425),(2286802714752, 580179473040),(331518853248, 581470271760),(18979495100672, 242220270105),(18979495100672, 311207072265),(17776938909952, 379941228690),(1331509133568, 448642949265),(1331509133568, 517094973840),(2568459682048, 581519483145),(2568459681792, 581519483145)],
![(0, 0),(2568459681792, 581453517600),(884901740544, 576184488720),(884901740544, 580732097040),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2568459682048, 581436740385),(2568459682048, 581453517600),(884901740800, 576184488720),(884901740800, 580732097040),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(6752831570176, 581436740385),(6752831570176, 581453517600),(5653319975168, 581470294800),(1421772652800, 580714402320),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5798240469248, 581515383585),(5798240469248, 581516432160),(1331509133568, 580447910160),(1331509133568, 580732070160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5798240469248, 516744816945),(5798240469248, 581453494560),(1468948054272, 516023400705),(1468948054272, 580732070160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11005351444608, 581436717345),(8840722546944, 555749946000),(123214004480, 560313098640),(18778739998976, 242502410505),(6752831570176, 568920842640),(1468948054272, 379941232905),(17706141155584, 448643928210),(4589311033600, 517093990545),(8987357544704, 581519483280),(8987357544448, 581519483145)],
![(0, 0),(11150878081024, 581453517600),(8987357544448, 560047864080),(884901740544, 564608248080),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11150878081280, 581436740385),(11150878081280, 581453517600),(8987357544704, 560047864080),(884901740800, 564608248080),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11005351444608, 551454978585),(2286802714752, 556018131465),(2286802714752, 560329871625),(18850646081792, 242503393545),(5798240469248, 310939681305),(18770150097152, 379941228690),(18770150097152, 448643932305),(5653319975168, 517093990800),(11150878081280, 581519483145),(11150878081024, 581519483145)],
![(0, 0),(11150878081024, 555752895120),(2568459681792, 580447910160),(2568459681792, 580732070160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11295798608000, 581515383585),(11150878081280, 555752895120),(2568459682048, 580447910160),(2568459682048, 580732070160),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(18778739998976, 517012230930),(18778739998976, 517029008130),(18770150097152, 581470294800),(17706141155584, 580716368400),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(18979495100672, 581515383585),(18979495100672, 581516432160),(18770150097152, 580447910160),(17776938909952, 581487071760),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(18979495100672, 517012207905),(18850646081792, 581516432160),(18778739998976, 580447910160),(17785528811776, 581487071760),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(23381819269184, 581519315745),(18979495100672, 580177506960),(18979495100672, 580462653840),(18850646081792, 580732068240),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11295798608000, 551454978585),(11295798608000, 556018315785),(11295798608000, 560329994505),(11295798608000, 564625940745),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_0 : ∀ v:Fin 10, rawGood 10 223617152 v.val cores10 (transitions10 0 v).1 (transitions10 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_1 : ∀ v:Fin 10, rawGood 10 1418215552 v.val cores10 (transitions10 1 v).1 (transitions10 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_2 : ∀ v:Fin 10, rawGood 10 1451769856 v.val cores10 (transitions10 2 v).1 (transitions10 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_3 : ∀ v:Fin 10, rawGood 10 1451769984 v.val cores10 (transitions10 3 v).1 (transitions10 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_4 : ∀ v:Fin 10, rawGood 10 1728323712 v.val cores10 (transitions10 4 v).1 (transitions10 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_5 : ∀ v:Fin 10, rawGood 10 1883512960 v.val cores10 (transitions10 5 v).1 (transitions10 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_6 : ∀ v:Fin 10, rawGood 10 3892355200 v.val cores10 (transitions10 6 v).1 (transitions10 6 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_7 : ∀ v:Fin 10, rawGood 10 3909632128 v.val cores10 (transitions10 7 v).1 (transitions10 7 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_8 : ∀ v:Fin 10, rawGood 10 3910139904 v.val cores10 (transitions10 8 v).1 (transitions10 8 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_9 : ∀ v:Fin 10, rawGood 10 3910156288 v.val cores10 (transitions10 9 v).1 (transitions10 9 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_10 : ∀ v:Fin 10, rawGood 10 3910156416 v.val cores10 (transitions10 10 v).1 (transitions10 10 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_11 : ∀ v:Fin 10, rawGood 10 4035461248 v.val cores10 (transitions10 11 v).1 (transitions10 11 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_12 : ∀ v:Fin 10, rawGood 10 5016522816 v.val cores10 (transitions10 12 v).1 (transitions10 12 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_13 : ∀ v:Fin 10, rawGood 10 6182944768 v.val cores10 (transitions10 13 v).1 (transitions10 13 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_14 : ∀ v:Fin 10, rawGood 10 6182944896 v.val cores10 (transitions10 14 v).1 (transitions10 14 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_15 : ∀ v:Fin 10, rawGood 10 11350327424 v.val cores10 (transitions10 15 v).1 (transitions10 15 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_16 : ∀ v:Fin 10, rawGood 10 11547197568 v.val cores10 (transitions10 16 v).1 (transitions10 16 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_17 : ∀ v:Fin 10, rawGood 10 13694673024 v.val cores10 (transitions10 17 v).1 (transitions10 17 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_18 : ∀ v:Fin 10, rawGood 10 17553432704 v.val cores10 (transitions10 18 v).1 (transitions10 18 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_19 : ∀ v:Fin 10, rawGood 10 19940261888 v.val cores10 (transitions10 19 v).1 (transitions10 19 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_20 : ∀ v:Fin 10, rawGood 10 19940262016 v.val cores10 (transitions10 20 v).1 (transitions10 20 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_21 : ∀ v:Fin 10, rawGood 10 21779058752 v.val cores10 (transitions10 21 v).1 (transitions10 21 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_22 : ∀ v:Fin 10, rawGood 10 22284607488 v.val cores10 (transitions10 22 v).1 (transitions10 22 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_23 : ∀ v:Fin 10, rawGood 10 22284607616 v.val cores10 (transitions10 23 v).1 (transitions10 23 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_24 : ∀ v:Fin 10, rawGood 10 35777953920 v.val cores10 (transitions10 24 v).1 (transitions10 24 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_25 : ∀ v:Fin 10, rawGood 10 36914348160 v.val cores10 (transitions10 25 v).1 (transitions10 25 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_26 : ∀ v:Fin 10, rawGood 10 37182775424 v.val cores10 (transitions10 26 v).1 (transitions10 26 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_27 : ∀ v:Fin 10, rawGood 10 45636259968 v.val cores10 (transitions10 27 v).1 (transitions10 27 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row10_28 : ∀ v:Fin 10, rawGood 10 56373678144 v.val cores10 (transitions10 28 v).1 (transitions10 28 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all10 (i:Fin 29) (v:Fin 10):rawGood 10 (cores9[i.val]!) v.val cores10 (transitions10 i v).1 (transitions10 i v).2 := by
  fin_cases i
  · exact row10_0 v
  · exact row10_1 v
  · exact row10_2 v
  · exact row10_3 v
  · exact row10_4 v
  · exact row10_5 v
  · exact row10_6 v
  · exact row10_7 v
  · exact row10_8 v
  · exact row10_9 v
  · exact row10_10 v
  · exact row10_11 v
  · exact row10_12 v
  · exact row10_13 v
  · exact row10_14 v
  · exact row10_15 v
  · exact row10_16 v
  · exact row10_17 v
  · exact row10_18 v
  · exact row10_19 v
  · exact row10_20 v
  · exact row10_21 v
  · exact row10_22 v
  · exact row10_23 v
  · exact row10_24 v
  · exact row10_25 v
  · exact row10_26 v
  · exact row10_27 v
  · exact row10_28 v
end BEightForest
namespace BEightForest
def transitions11 : Fin 42 → Fin 11 → Nat×Nat := ![![(3475786301952, 8822474511265),(3475786301952, 9995284677280),(9010816707854848, 2788613648410),(9010816707854848, 3952833880330),(81957656592896, 4988104822810),(81957656592896, 6152325054730),(41313307329024, 7186673905690),(41313307329024, 8350862680330),(41036298846720, 9442289660065),(41036298846720, 10477124133280),(41036298846208, 10477124133130)],
![(573430764274176, 9315890274610),(573430764274176, 9316158709810),(41027708912128, 10386917401360),(41027708912128, 10459947508240),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(117235427967488, 10477124165665),(41036298846208, 8891510901280),(41036298846208, 10064288561680),(9052899888070656, 3888392901280),(9052899888070656, 5052344705440),(722999796039680, 6151524983200),(126171140587520, 7187415175840),(126171140587520, 8351099593120),(117239789649920, 9442304465440),(117239789649920, 10477124135440),(117239789387776, 10477124133280)],
![(9010816707854848, 10447345695265),(9010816707854848, 10451640662560),(41036298846720, 10064288561680),(18055426218394112, 10137570322960),(4549300260700672, 10206811728400),(722724918133248, 10274756504080),(196127567905280, 10344247601680),(117375047565824, 10412683897360),(117239756096000, 10477124166160),(117239789650432, 10477124135440),(117239789649920, 10477124133130)],
![(2257894380732672, 10475531418145),(81957656592896, 10382686243360),(41313307329024, 10455652514320),(19146381180666368, 10134081508000),(18060166771638784, 10206811726240),(1286017378288128, 10275545883040),(198737817371136, 10344247599520),(196127567905280, 8351099588770),(117375047565824, 9446331981985),(126171140588032, 10477124133280),(126171140587520, 10477124133130)],
![(41507654599168, 8143413551410),(41507654599168, 8147960176690),(41507654599168, 10471790125840),(41507654599168, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(54576157884672, 10402548501025),(54576157884672, 10471520680480),(54576157884672, 10476068289040),(18307281464656384, 3948825281050),(18307281464656384, 5052615037450),(18307281464656384, 6152377278730),(189941724480000, 7251854430370),(189941724480000, 8351114338465),(189941724480000, 9446331982240),(339475305726464, 10477124133130),(339475305725952, 10477124133130)],
![(573430764274176, 8827845292705),(573430764274176, 9996092060320),(41507654599168, 6775399452835),(41507654599168, 7943630491810),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2331540721828096, 10475531418145),(81957656592896, 9995840340640),(81957656592896, 10069105455520),(18060166771638784, 3949310906890),(18060166771638784, 5052864733450),(1215786073063936, 10271518364320),(1215786073063936, 10344248582560),(722724918133248, 8350815490210),(722724918133248, 9446316253345),(722999796040192, 10477124133280),(722999796039680, 10477124133130)],
![(117235427967488, 8823063786145),(117235427967488, 9995840402080),(41027708912128, 2853843505315),(41027708912128, 3953355133090),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(4549300260700672, 9416300929330),(4549300260700672, 9420595896370),(4549300260700672, 10455935656720),(4549300260700672, 10460230623760),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(0, 0),(117239789387776, 8960502768400),(117239789387776, 10133279384080),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(9052899888070656, 10451640689440),(9052899888070656, 10455935656720),(117239789649920, 10133279384080),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(9052899888071168, 10447345722145),(9052899888071168, 10451640689440),(9052899888071168, 10455935656720),(117239789650432, 10133279384080),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(1215786073063936, 9444739293970),(1215786073063936, 9445007729410),(1206989980172800, 10476068315920),(117375047565824, 10459978965520),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(2341685979906048, 10475799880480),(722999796039680, 10387484615440),(126171140587520, 10459978965520),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2341685979906560, 10475531445025),(2341685979906560, 10475799880480),(722999796040192, 10387484615440),(126171140588032, 10459978965520),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(1421394202132992, 10477041394465),(1421394202132992, 10477058171680),(1206989980172800, 10455683971600),(189941724480000, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(1286017378288128, 9444723565330),(1286017378288128, 9444992000770),(1285742500512256, 10476068315920),(722724918133248, 10460230623760),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(1421394202132992, 9444739267105),(1289452806799872, 10477058171680),(1215786073063936, 10455683971600),(198737817371136, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2331540721828096, 10378391335585),(2257894380732672, 10451357545120),(54576157884672, 10455917932960),(19426464042648064, 3948825281050),(18166818854208000, 5048838201370),(1421394202132992, 6152124633610),(18059891893862912, 7251872125090),(1285742500512256, 8351099592865),(1206989980172800, 9446331982240),(2341685979906560, 10477124133130),(2341685979906048, 10477124133130)],
![(0, 0),(2341685979906048, 10382685321760),(2341685979906048, 10455683971600),(339475305725952, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2556090201997568, 10477041394465),(2341685979906560, 10382685321760),(2341685979906560, 10455683971600),(339475305726464, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(6765880251908608, 10475531445025),(6765880251908608, 10475799880480),(5639980345197056, 10476068315920),(196127567905280, 10459944559120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5920338084954624, 10477041394465),(5920338084954624, 10477058171680),(1285742500512256, 10455649565200),(1285742500512256, 10460212898320),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5929391603351680, 10477120037665),(1421394202132992, 10451357545120),(1421394202132992, 10455919899040),(1289452806799872, 10460230590880),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5920338084954624, 9440460089905),(5920338084954624, 10475799853600),(1286017378288128, 9424841685505),(1286017378288128, 10460212898320),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11260399773090048, 10475531418145),(9010816707854848, 9996072399520),(41313307329024, 10069102260640),(19146381180666368, 3953337442570),(6765880251908608, 10206827454880),(1286017378288128, 6152329109770),(1215786073063936, 7251856400650),(18055426218394112, 8351115317410),(4549300260700672, 9446079340705),(9052899888071168, 10477124133280),(9052899888070656, 10477124133130)],
![(0, 0),(11269479879278592, 10475799880480),(9052899888070656, 10064811538960),(126171140587520, 10137821981200),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11269479879279104, 10475531445025),(11269479879279104, 10475799880480),(9052899888071168, 10064811538960),(126171140588032, 10137821981200),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11260399773090048, 9927368651290),(2257894380732672, 10000382784010),(2257894380732672, 10069370691850),(19286001432199680, 3953354154250),(5920338084954624, 5048334877210),(1289452806799872, 6152377278730),(19146106302890496, 7251872125090),(19146106302890496, 8351115321505),(5639980345197056, 9446330999200),(11269479879279104, 10477124133130),(11269479879278592, 10477124133130)],
![(0, 0),(11269479879278592, 9996092060320),(2341685979906048, 10069102506400),(2341685979906048, 10138090348960),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11549837619167488, 10477041394465),(11269479879279104, 9996092060320),(2341685979906560, 10069102506400),(2341685979906560, 10138090348960),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(11549837619167488, 9927372583450),(2556090201997568, 10451357545120),(2556090201997568, 10455919899040),(2556090201997568, 10460230590880),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19146381180666368, 9444739293970),(19146381180666368, 9445007729410),(19146106302890496, 10476068315920),(18055426218394112, 10459947508240),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(18307281464656384, 10477041394465),(18307281464656384, 10477058171680),(18059891893862912, 10471789142800),(18059891893862912, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(18166818854208000, 9442221728305),(18166818854208000, 10477058171680),(18060166771638784, 9440996991745),(18060166771638784, 10476336751120),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19426464042648064, 10477041394465),(19426464042648064, 10477058171680),(19146106302890496, 10455652514320),(18059891893862912, 10460212898320),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19426464042648064, 9444739267105),(19286001432199680, 10477058171680),(19146381180666368, 10455652514320),(18060166771638784, 9429420747265),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19299315558154368, 10477120037665),(19286001432199680, 10451357545120),(18166818854208000, 10476052560400),(18166818854208000, 10476336720400),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19299315558154368, 9445981825585),(19426464042648064, 10451357545120),(18307281464656384, 10476052560400),(18166818854208000, 10460229607840),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(19299315558154368, 9415984354090),(19299315558154368, 9420280300330),(19299315558154368, 10455934644490),(19299315558154368, 10460230590730),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_0 : ∀ v:Fin 11, rawGood 11 40074510592 v.val cores11 (transitions11 0 v).1 (transitions11 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_1 : ∀ v:Fin 11, rawGood 11 113955111168 v.val cores11 (transitions11 1 v).1 (transitions11 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_2 : ∀ v:Fin 11, rawGood 11 114491981824 v.val cores11 (transitions11 2 v).1 (transitions11 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_3 : ∀ v:Fin 11, rawGood 11 114491982080 v.val cores11 (transitions11 3 v).1 (transitions11 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_4 : ∀ v:Fin 11, rawGood 11 123214004480 v.val cores11 (transitions11 4 v).1 (transitions11 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_5 : ∀ v:Fin 11, rawGood 11 128918257920 v.val cores11 (transitions11 5 v).1 (transitions11 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_6 : ∀ v:Fin 11, rawGood 11 331518853248 v.val cores11 (transitions11 6 v).1 (transitions11 6 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_7 : ∀ v:Fin 11, rawGood 11 705517617408 v.val cores11 (transitions11 7 v).1 (transitions11 7 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_8 : ∀ v:Fin 11, rawGood 11 706054488320 v.val cores11 (transitions11 8 v).1 (transitions11 8 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_9 : ∀ v:Fin 11, rawGood 11 743029506304 v.val cores11 (transitions11 9 v).1 (transitions11 9 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_10 : ∀ v:Fin 11, rawGood 11 743302037760 v.val cores11 (transitions11 10 v).1 (transitions11 10 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_11 : ∀ v:Fin 11, rawGood 11 743306166272 v.val cores11 (transitions11 11 v).1 (transitions11 11 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_12 : ∀ v:Fin 11, rawGood 11 743306231808 v.val cores11 (transitions11 12 v).1 (transitions11 12 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_13 : ∀ v:Fin 11, rawGood 11 743306232064 v.val cores11 (transitions11 13 v).1 (transitions11 13 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_14 : ∀ v:Fin 11, rawGood 11 747462787328 v.val cores11 (transitions11 14 v).1 (transitions11 14 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_15 : ∀ v:Fin 11, rawGood 11 884901740544 v.val cores11 (transitions11 15 v).1 (transitions11 15 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_16 : ∀ v:Fin 11, rawGood 11 884901740800 v.val cores11 (transitions11 16 v).1 (transitions11 16 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_17 : ∀ v:Fin 11, rawGood 11 1331509133568 v.val cores11 (transitions11 17 v).1 (transitions11 17 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_18 : ∀ v:Fin 11, rawGood 11 1421772652800 v.val cores11 (transitions11 18 v).1 (transitions11 18 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_19 : ∀ v:Fin 11, rawGood 11 1468948054272 v.val cores11 (transitions11 19 v).1 (transitions11 19 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_20 : ∀ v:Fin 11, rawGood 11 2286802714752 v.val cores11 (transitions11 20 v).1 (transitions11 20 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_21 : ∀ v:Fin 11, rawGood 11 2568459681792 v.val cores11 (transitions11 21 v).1 (transitions11 21 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_22 : ∀ v:Fin 11, rawGood 11 2568459682048 v.val cores11 (transitions11 22 v).1 (transitions11 22 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_23 : ∀ v:Fin 11, rawGood 11 4589311033600 v.val cores11 (transitions11 23 v).1 (transitions11 23 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_24 : ∀ v:Fin 11, rawGood 11 5653319975168 v.val cores11 (transitions11 24 v).1 (transitions11 24 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_25 : ∀ v:Fin 11, rawGood 11 5798240469248 v.val cores11 (transitions11 25 v).1 (transitions11 25 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_26 : ∀ v:Fin 11, rawGood 11 6752831570176 v.val cores11 (transitions11 26 v).1 (transitions11 26 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_27 : ∀ v:Fin 11, rawGood 11 8840722546944 v.val cores11 (transitions11 27 v).1 (transitions11 27 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_28 : ∀ v:Fin 11, rawGood 11 8987357544448 v.val cores11 (transitions11 28 v).1 (transitions11 28 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_29 : ∀ v:Fin 11, rawGood 11 8987357544704 v.val cores11 (transitions11 29 v).1 (transitions11 29 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_30 : ∀ v:Fin 11, rawGood 11 11005351444608 v.val cores11 (transitions11 30 v).1 (transitions11 30 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_31 : ∀ v:Fin 11, rawGood 11 11150878081024 v.val cores11 (transitions11 31 v).1 (transitions11 31 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_32 : ∀ v:Fin 11, rawGood 11 11150878081280 v.val cores11 (transitions11 32 v).1 (transitions11 32 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_33 : ∀ v:Fin 11, rawGood 11 11295798608000 v.val cores11 (transitions11 33 v).1 (transitions11 33 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_34 : ∀ v:Fin 11, rawGood 11 17706141155584 v.val cores11 (transitions11 34 v).1 (transitions11 34 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_35 : ∀ v:Fin 11, rawGood 11 17776938909952 v.val cores11 (transitions11 35 v).1 (transitions11 35 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_36 : ∀ v:Fin 11, rawGood 11 17785528811776 v.val cores11 (transitions11 36 v).1 (transitions11 36 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_37 : ∀ v:Fin 11, rawGood 11 18770150097152 v.val cores11 (transitions11 37 v).1 (transitions11 37 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_38 : ∀ v:Fin 11, rawGood 11 18778739998976 v.val cores11 (transitions11 38 v).1 (transitions11 38 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_39 : ∀ v:Fin 11, rawGood 11 18850646081792 v.val cores11 (transitions11 39 v).1 (transitions11 39 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_40 : ∀ v:Fin 11, rawGood 11 18979495100672 v.val cores11 (transitions11 40 v).1 (transitions11 40 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row11_41 : ∀ v:Fin 11, rawGood 11 23381819269184 v.val cores11 (transitions11 41 v).1 (transitions11 41 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all11 (i:Fin 42) (v:Fin 11):rawGood 11 (cores10[i.val]!) v.val cores11 (transitions11 i v).1 (transitions11 i v).2 := by
  fin_cases i
  · exact row11_0 v
  · exact row11_1 v
  · exact row11_2 v
  · exact row11_3 v
  · exact row11_4 v
  · exact row11_5 v
  · exact row11_6 v
  · exact row11_7 v
  · exact row11_8 v
  · exact row11_9 v
  · exact row11_10 v
  · exact row11_11 v
  · exact row11_12 v
  · exact row11_13 v
  · exact row11_14 v
  · exact row11_15 v
  · exact row11_16 v
  · exact row11_17 v
  · exact row11_18 v
  · exact row11_19 v
  · exact row11_20 v
  · exact row11_21 v
  · exact row11_22 v
  · exact row11_23 v
  · exact row11_24 v
  · exact row11_25 v
  · exact row11_26 v
  · exact row11_27 v
  · exact row11_28 v
  · exact row11_29 v
  · exact row11_30 v
  · exact row11_31 v
  · exact row11_32 v
  · exact row11_33 v
  · exact row11_34 v
  · exact row11_35 v
  · exact row11_36 v
  · exact row11_37 v
  · exact row11_38 v
  · exact row11_39 v
  · exact row11_40 v
  · exact row11_41 v
end BEightForest
namespace BEightForest
def transitions12 : Fin 58 → Fin 12 → Nat×Nat := ![![(2433305803228160, 158820987151281),(2433305803228160, 177585714926256),(18449181845741896704, 45786320830491),(18449181845741896704, 64413845582091),(149235768479974400, 80973676437531),(149235768479974400, 99592643764491),(11981532961440768, 117202999394571),(7127240664417280, 133756088561691),(7127240664417280, 152378816078091),(7118410346398720, 169841869861041),(7118410346398720, 186398984577456),(7118410346397696, 186398984577291)],
![(1155790147758326784, 167814947451186),(1155790147758326784, 167819242418226),(7118272907445248, 184882363216656),(7118272907445248, 186055139832336),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(84042270783308800, 186398984613921),(7118410346397696, 159924590627616),(7118410346397696, 178689553283856),(18454152617686728704, 63382816821936),(18454152617686728704, 82010340532656),(167849280702251008, 98574675612336),(167849280702251008, 117202199323056),(84609653409841152, 133751780938416),(84609653409841152, 152378801332656),(84042340038082560, 169841633008416),(84042340038082560, 186398984579856),(84042340037033984, 186398984577456)],
![(18449181845741896704, 185853810064161),(18449181845741896704, 185922529540896),(7118410346398720, 178689553283856),(36900606420326548480, 179862329895696),(9230780580831953920, 180974444030736),(235359294647698432, 182069170154256),(165104899679323136, 183172961872656),(93603658525049856, 184272723127056),(84046703456420864, 185364150168336),(84042339769648128, 186398984614416),(84042340038083584, 186398984579856),(84042340038082560, 186398984577291)],
![(4614273375513346560, 186369206139681),(149235768479974400, 184819259755296),(7127240664417280, 185986420325136),(39201918324807566336, 179810791068336),(36900898873104925696, 180974444028336),(2327327483735049216, 182074237723056),(327236667973305344, 183173716844976),(93757572838327296, 184272723124656),(93603658525049856, 152378801328306),(84046703456420864, 169906310160561),(84609653409842176, 186398984577456),(84609653409841152, 186398984577291)],
![(81681636630463488, 167609594327841),(81681636630463488, 185205806904096),(7133648755622912, 186308574360336),(7133648755622912, 186381839413776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(82244775495074304, 185201511844641),(82244775495074304, 186305050065696),(7973864550433280, 186377544416016),(37475063836472247296, 64354017083931),(37475063836472247296, 82014654108171),(36914480032073909248, 99477955678251),(599849572306781184, 117203017212171),(327227871880807424, 134794700853426),(93194622885430272, 152382842609841),(93194622885430272, 169906310160816),(111771971347809280, 186398984577291),(111771971347808256, 186398984577291)],
![(4621344824417845760, 186369206139681),(149235768479974400, 177602896868016),(11981532961440768, 185986719169296),(36975169784049566720, 179874932466096),(36900898873104925696, 81954237452811),(2469152389090247680, 182009560568496),(2318324682526819328, 183173731590576),(93757572838327296, 134794936787211),(235359294647698432, 152382560473266),(165104899679323136, 169906292465841),(167849280702252032, 186398984577456),(167849280702251008, 186398984577291)],
![(84042270783308800, 158830149579441),(84042270783308800, 177594592146096),(7118272907445248, 46834308616371),(7118272907445248, 64426494660786),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(9230780580831953920, 169357108162866),(9230780580831953920, 169425827639346),(9230780580831953920, 185991249048336),(9230780580831953920, 186059968524816),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(0, 0),(84042340037033984, 161029172867856),(84042340037033984, 179793615434256),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(18454152617686728704, 185922529571616),(18454152617686728704, 185991249048336),(84042340038082560, 179793615434256),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(18454152617686729728, 185853810094881),(18454152617686729728, 185922529571616),(18454152617686729728, 185991249048336),(84042340038083584, 179793615434256),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2318324682526819328, 169876531753746),(2318324682526819328, 169880826721026),(2317761732573922304, 186377796104976),(84046703456420864, 186055438676496),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(4624167691740512256, 186373501137696),(167849280702251008, 184887978341136),(84609653409841152, 186055438676496),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(4624167691740513280, 186369206170401),(4624167691740513280, 186373501137696),(167849280702252032, 184887978341136),(84609653409842176, 186055438676496),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(599849572306781184, 186397391893281),(599849572306781184, 186397660328736),(93194622885430272, 186309329335056),(93194622885430272, 186382091072016),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2327327483735049216, 169876516025106),(2327327483735049216, 169880810992386),(2327318687642551296, 186377796104976),(165104899679323136, 186055909552656),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(312182146108490752, 169840277238321),(312182146108490752, 186397660328736),(93757572838327296, 169816654918401),(93757572838327296, 186382091072016),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(111771971347808256, 185205774463776),(111771971347808256, 186309329335056),(111771971347808256, 186382091072016),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(618426920769683968, 186397391893281),(111771971347809280, 185205774463776),(111771971347809280, 186309329335056),(111771971347809280, 186382091072016),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(1155790147758326784, 158911183532721),(1155790147758326784, 177602896868016),(7133648755622912, 126071874261171),(7133648755622912, 144763571867826),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2469152389090247680, 169876516025106),(2469152389090247680, 169880810992386),(2469143592997749760, 186377796104976),(235359294647698432, 186055941992976),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(0, 0),(4774995398303940608, 186373501137696),(167849280702251008, 178698443897616),(167849280702251008, 179870685735696),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(4774995398303941632, 186369206170401),(4774995398303941632, 186373501137696),(167849280702252032, 178698443897616),(167849280702252032, 179870685735696),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2891935492033741824, 186397391893281),(2891935492033741824, 186397660328736),(2317761732573922304, 185986719169296),(93194622885430272, 186059685374736),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2891935492033741824, 169876531723041),(2604268065835451392, 186397660328736),(2318324682526819328, 185986719169296),(93757572838327296, 169567010958081),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2901492447102370816, 186397391893281),(2901492447102370816, 186397660328736),(2469143592997749760, 185987222485776),(327227871880807424, 186381807956496),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2901492447102370816, 169876515994401),(2613270867043681280, 186397660328736),(2469152389090247680, 185987222485776),(327236667973305344, 186381807956496),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2631535949875642624, 186398901842721),(2604268065835451392, 185917999690416),(312182146108490752, 186377544416016),(312182146108490752, 186382091037456),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2631535949875642624, 169900439251761),(2891935492033741824, 185917999690416),(599849572306781184, 186377544416016),(312182146108490752, 186059952759216),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(4621344824417845760, 184749785301681),(4614273375513346560, 185917952504496),(7973864550433280, 185990962950576),(39776117922791162880, 64354017083931),(37187396410273956864, 82018664915211),(2901492447102370816, 99606807646731),(312182146108490752, 117138577956891),(36900890077012427776, 134794952511666),(2327318687642551296, 152382827864241),(2317761732573922304, 169906310160816),(4624167691740513280, 186398984577291),(4624167691740512256, 186398984577291)],
![(4621344824417845760, 176503133520411),(4621344824417845760, 177671615296011),(82244775495074304, 178775417647371),(37186842256413557760, 64362052460571),(37186842256413557760, 82018678677771),(2891935492033741824, 99538387075611),(2891935492033741824, 117199008371211),(36975160987957068800, 134794952511666),(2469143592997749760, 152382543765681),(2469143592997749760, 169906294432176),(4774995398303941632, 186398984577291),(4774995398303940608, 186398984577291)],
![(0, 0),(4774995398303940608, 184819259816736),(4624167691740512256, 185986719169296),(111771971347808256, 186059685374736),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5198341451200856576, 186397391893281),(4774995398303941632, 184819259816736),(4624167691740513280, 185986719169296),(111771971347809280, 186059685374736),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(5198341451200856576, 184749784380081),(5198341451200856576, 185917999690416),(618426920769683968, 186377544416016),(618426920769683968, 186382091037456),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(13837926698433643520, 186369206170401),(13837926698433643520, 186373501137696),(11532083689220473856, 186377796104976),(93603658525049856, 186055387558416),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(12106292083296568320, 186397391893281),(12106292083296568320, 186397660328736),(2327318687642551296, 185986668051216),(2327318687642551296, 186059682425616),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(12142285416736882944, 186398901842721),(2901492447102370816, 185917948572336),(2901492447102370816, 185990962950576),(2613270867043681280, 186059950793136),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(2631535949875642624, 169352028754731),(2631535949875642624, 169420763956011),(2631535949875642624, 185991233286411),(2631535949875642624, 186059968487691),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(12106292083296568320, 169808079694641),(12106292083296568320, 186373501106976),(2327327483735049216, 169493977905921),(2327327483735049216, 186059682425616),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(23058545137198301696, 186369206139681),(18449181845741896704, 177602372907696),(7127240664417280, 178771122684336),(39201918324807566336, 64425956942091),(13837926698433643520, 180974711415216),(2469152389090247680, 99610013344011),(2327327483735049216, 117203002466571),(2318324682526819328, 134794936787211),(36900606420326548480, 152382843588786),(9230780580831953920, 169902282645681),(18454152617686729728, 186398984577456),(18454152617686728704, 186398984577291)],
![(0, 0),(23061298735288418304, 186373501137696),(18454152617686728704, 178702156839696),(84609653409841152, 179870634617616),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(23061298735288419328, 186369206170401),(23061298735288419328, 186373501137696),(18454152617686729728, 178702156839696),(84609653409842176, 179870634617616),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(23058545137198301696, 176503364596251),(4614273375513346560, 177671611056651),(4614273375513346560, 178775417647371),(39487896342732473344, 64426476970251),(12106292083296568320, 81946201096731),(2613270867043681280, 99610817470731),(2604268065835451392, 117203019178251),(39201909528715068416, 134794952511666),(39201909528715068416, 152382843592881),(11532083689220473856, 169906057519536),(23061298735288419328, 186398984577291),(23061298735288418304, 186398984577291)],
![(0, 0),(23061298735288418304, 177602896868016),(4624167691740512256, 178771122991536),(4624167691740512256, 179874929516976),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(23635507129365037568, 186397391893281),(23061298735288419328, 177602896868016),(4624167691740513280, 178771122991536),(4624167691740513280, 179874929516976),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(23635507129365037568, 176503385240091),(5198341451200856576, 177671611363851),(5198341451200856576, 178775417893131),(5198341451200856576, 179875197886731),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(39201918324807566336, 169876531753746),(39201918324807566336, 169880826721026),(39201909528715068416, 186377796104976),(36900606420326548480, 186055139832336),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(37475063836472247296, 186397391893281),(37475063836472247296, 186397660328736),(36975160987957068800, 186309345063696),(36900890077012427776, 186381839413776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(37187396410273956864, 169904717476641),(37186842256413557760, 186397660328736),(36975169784049566720, 186309345063696),(36900898873104925696, 186381839413776),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(37218473002592764160, 186398901842721),(37187396410273956864, 186304545766176),(37186842256413557760, 186377544416016),(36914480032073909248, 186398197199376),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(37201021554036703488, 169906227426081),(37475063836472247296, 186304545766176),(37475063836472247296, 186377544416016),(36914480032073909248, 186059950793136),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(39776117922791162880, 186397391893281),(39776117922791162880, 186397660328736),(39201909528715068416, 185986671983376),(36900890077012427776, 186059682425616),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(39776117922791162880, 169876531723041),(39487896342732473344, 186397660328736),(39201918324807566336, 185986671983376),(36900898873104925696, 169567008008961),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(39523889676172787968, 186398901842721),(39487896342732473344, 185917952504496),(37187396410273956864, 185990962950576),(37187396410273956864, 186059950793136),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(39523889676172787968, 185849233027611),(37218473002592764160, 186373217989296),(37218473002592764160, 186377780343216),(37201021554036703488, 186382091035056),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)],
![(39523889676172787968, 169900439251761),(39776117922791162880, 185917952504496),(37475063836472247296, 185990962950576),(37186842256413557760, 186059950793136),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0)]]
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_0 : ∀ v:Fin 12, rawGood 12 3475786301952 v.val cores12 (transitions12 0 v).1 (transitions12 0 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_1 : ∀ v:Fin 12, rawGood 12 41027708912128 v.val cores12 (transitions12 1 v).1 (transitions12 1 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_2 : ∀ v:Fin 12, rawGood 12 41036298846208 v.val cores12 (transitions12 2 v).1 (transitions12 2 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_3 : ∀ v:Fin 12, rawGood 12 41036298846720 v.val cores12 (transitions12 3 v).1 (transitions12 3 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_4 : ∀ v:Fin 12, rawGood 12 41313307329024 v.val cores12 (transitions12 4 v).1 (transitions12 4 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_5 : ∀ v:Fin 12, rawGood 12 41507654599168 v.val cores12 (transitions12 5 v).1 (transitions12 5 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_6 : ∀ v:Fin 12, rawGood 12 54576157884672 v.val cores12 (transitions12 6 v).1 (transitions12 6 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_7 : ∀ v:Fin 12, rawGood 12 81957656592896 v.val cores12 (transitions12 7 v).1 (transitions12 7 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_8 : ∀ v:Fin 12, rawGood 12 117235427967488 v.val cores12 (transitions12 8 v).1 (transitions12 8 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_9 : ∀ v:Fin 12, rawGood 12 117239756096000 v.val cores12 (transitions12 9 v).1 (transitions12 9 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_10 : ∀ v:Fin 12, rawGood 12 117239789387776 v.val cores12 (transitions12 10 v).1 (transitions12 10 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_11 : ∀ v:Fin 12, rawGood 12 117239789649920 v.val cores12 (transitions12 11 v).1 (transitions12 11 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_12 : ∀ v:Fin 12, rawGood 12 117239789650432 v.val cores12 (transitions12 12 v).1 (transitions12 12 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_13 : ∀ v:Fin 12, rawGood 12 117375047565824 v.val cores12 (transitions12 13 v).1 (transitions12 13 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_14 : ∀ v:Fin 12, rawGood 12 126171140587520 v.val cores12 (transitions12 14 v).1 (transitions12 14 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_15 : ∀ v:Fin 12, rawGood 12 126171140588032 v.val cores12 (transitions12 15 v).1 (transitions12 15 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_16 : ∀ v:Fin 12, rawGood 12 189941724480000 v.val cores12 (transitions12 16 v).1 (transitions12 16 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_17 : ∀ v:Fin 12, rawGood 12 196127567905280 v.val cores12 (transitions12 17 v).1 (transitions12 17 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_18 : ∀ v:Fin 12, rawGood 12 198737817371136 v.val cores12 (transitions12 18 v).1 (transitions12 18 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_19 : ∀ v:Fin 12, rawGood 12 339475305725952 v.val cores12 (transitions12 19 v).1 (transitions12 19 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_20 : ∀ v:Fin 12, rawGood 12 339475305726464 v.val cores12 (transitions12 20 v).1 (transitions12 20 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_21 : ∀ v:Fin 12, rawGood 12 573430764274176 v.val cores12 (transitions12 21 v).1 (transitions12 21 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_22 : ∀ v:Fin 12, rawGood 12 722724918133248 v.val cores12 (transitions12 22 v).1 (transitions12 22 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_23 : ∀ v:Fin 12, rawGood 12 722999796039680 v.val cores12 (transitions12 23 v).1 (transitions12 23 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_24 : ∀ v:Fin 12, rawGood 12 722999796040192 v.val cores12 (transitions12 24 v).1 (transitions12 24 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_25 : ∀ v:Fin 12, rawGood 12 1206989980172800 v.val cores12 (transitions12 25 v).1 (transitions12 25 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_26 : ∀ v:Fin 12, rawGood 12 1215786073063936 v.val cores12 (transitions12 26 v).1 (transitions12 26 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_27 : ∀ v:Fin 12, rawGood 12 1285742500512256 v.val cores12 (transitions12 27 v).1 (transitions12 27 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_28 : ∀ v:Fin 12, rawGood 12 1286017378288128 v.val cores12 (transitions12 28 v).1 (transitions12 28 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_29 : ∀ v:Fin 12, rawGood 12 1289452806799872 v.val cores12 (transitions12 29 v).1 (transitions12 29 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_30 : ∀ v:Fin 12, rawGood 12 1421394202132992 v.val cores12 (transitions12 30 v).1 (transitions12 30 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_31 : ∀ v:Fin 12, rawGood 12 2257894380732672 v.val cores12 (transitions12 31 v).1 (transitions12 31 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_32 : ∀ v:Fin 12, rawGood 12 2331540721828096 v.val cores12 (transitions12 32 v).1 (transitions12 32 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_33 : ∀ v:Fin 12, rawGood 12 2341685979906048 v.val cores12 (transitions12 33 v).1 (transitions12 33 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_34 : ∀ v:Fin 12, rawGood 12 2341685979906560 v.val cores12 (transitions12 34 v).1 (transitions12 34 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_35 : ∀ v:Fin 12, rawGood 12 2556090201997568 v.val cores12 (transitions12 35 v).1 (transitions12 35 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_36 : ∀ v:Fin 12, rawGood 12 4549300260700672 v.val cores12 (transitions12 36 v).1 (transitions12 36 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_37 : ∀ v:Fin 12, rawGood 12 5639980345197056 v.val cores12 (transitions12 37 v).1 (transitions12 37 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_38 : ∀ v:Fin 12, rawGood 12 5920338084954624 v.val cores12 (transitions12 38 v).1 (transitions12 38 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_39 : ∀ v:Fin 12, rawGood 12 5929391603351680 v.val cores12 (transitions12 39 v).1 (transitions12 39 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_40 : ∀ v:Fin 12, rawGood 12 6765880251908608 v.val cores12 (transitions12 40 v).1 (transitions12 40 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_41 : ∀ v:Fin 12, rawGood 12 9010816707854848 v.val cores12 (transitions12 41 v).1 (transitions12 41 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_42 : ∀ v:Fin 12, rawGood 12 9052899888070656 v.val cores12 (transitions12 42 v).1 (transitions12 42 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_43 : ∀ v:Fin 12, rawGood 12 9052899888071168 v.val cores12 (transitions12 43 v).1 (transitions12 43 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_44 : ∀ v:Fin 12, rawGood 12 11260399773090048 v.val cores12 (transitions12 44 v).1 (transitions12 44 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_45 : ∀ v:Fin 12, rawGood 12 11269479879278592 v.val cores12 (transitions12 45 v).1 (transitions12 45 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_46 : ∀ v:Fin 12, rawGood 12 11269479879279104 v.val cores12 (transitions12 46 v).1 (transitions12 46 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_47 : ∀ v:Fin 12, rawGood 12 11549837619167488 v.val cores12 (transitions12 47 v).1 (transitions12 47 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_48 : ∀ v:Fin 12, rawGood 12 18055426218394112 v.val cores12 (transitions12 48 v).1 (transitions12 48 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_49 : ∀ v:Fin 12, rawGood 12 18059891893862912 v.val cores12 (transitions12 49 v).1 (transitions12 49 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_50 : ∀ v:Fin 12, rawGood 12 18060166771638784 v.val cores12 (transitions12 50 v).1 (transitions12 50 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_51 : ∀ v:Fin 12, rawGood 12 18166818854208000 v.val cores12 (transitions12 51 v).1 (transitions12 51 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_52 : ∀ v:Fin 12, rawGood 12 18307281464656384 v.val cores12 (transitions12 52 v).1 (transitions12 52 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_53 : ∀ v:Fin 12, rawGood 12 19146106302890496 v.val cores12 (transitions12 53 v).1 (transitions12 53 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_54 : ∀ v:Fin 12, rawGood 12 19146381180666368 v.val cores12 (transitions12 54 v).1 (transitions12 54 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_55 : ∀ v:Fin 12, rawGood 12 19286001432199680 v.val cores12 (transitions12 55 v).1 (transitions12 55 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_56 : ∀ v:Fin 12, rawGood 12 19299315558154368 v.val cores12 (transitions12 56 v).1 (transitions12 56 v).2 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem row12_57 : ∀ v:Fin 12, rawGood 12 19426464042648064 v.val cores12 (transitions12 57 v).1 (transitions12 57 v).2 := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem all12 (i:Fin 58) (v:Fin 12):rawGood 12 (cores11[i.val]!) v.val cores12 (transitions12 i v).1 (transitions12 i v).2 := by
  fin_cases i
  · exact row12_0 v
  · exact row12_1 v
  · exact row12_2 v
  · exact row12_3 v
  · exact row12_4 v
  · exact row12_5 v
  · exact row12_6 v
  · exact row12_7 v
  · exact row12_8 v
  · exact row12_9 v
  · exact row12_10 v
  · exact row12_11 v
  · exact row12_12 v
  · exact row12_13 v
  · exact row12_14 v
  · exact row12_15 v
  · exact row12_16 v
  · exact row12_17 v
  · exact row12_18 v
  · exact row12_19 v
  · exact row12_20 v
  · exact row12_21 v
  · exact row12_22 v
  · exact row12_23 v
  · exact row12_24 v
  · exact row12_25 v
  · exact row12_26 v
  · exact row12_27 v
  · exact row12_28 v
  · exact row12_29 v
  · exact row12_30 v
  · exact row12_31 v
  · exact row12_32 v
  · exact row12_33 v
  · exact row12_34 v
  · exact row12_35 v
  · exact row12_36 v
  · exact row12_37 v
  · exact row12_38 v
  · exact row12_39 v
  · exact row12_40 v
  · exact row12_41 v
  · exact row12_42 v
  · exact row12_43 v
  · exact row12_44 v
  · exact row12_45 v
  · exact row12_46 v
  · exact row12_47 v
  · exact row12_48 v
  · exact row12_49 v
  · exact row12_50 v
  · exact row12_51 v
  · exact row12_52 v
  · exact row12_53 v
  · exact row12_54 v
  · exact row12_55 v
  · exact row12_56 v
  · exact row12_57 v
end BEightForest
namespace BEightForest
def finalMap : Fin 80 → Nat := ![1341480284306,3414590661252,181603359545,2509726912691,2573899767987,3476361949348,2642773582003,2312142880947,3476333621428,2307595280563,3411688206484,3676801765556,1350103904916,250592277140,2268974261125,2446107890096,246549951140,1119415210870,3807851585968,2514538823861,3805905457333,241767453365,3475998273718,2311889256627,3805653860532,246787908230,3480137855157,2445051781301,3471970771124,1127219565220,1479200116916,3471970775204,3471970771124,3926041997428,3476094558388,3476094558388,3476411216053,3411670110388,3477387436213,3412660154548,3408096764084,3471787004084,3338721198705,3408096768164,3347966235044,2307847925923,2308086931573,177827711555,3476094558388,178299103925,3412660154548,3408096764084,3480656904372,3476333621428,3346959864449,3469064442240,3348233675173,2311890251907,181855097675,3480656904372,2243153072443,710402610050,3412659171508,3342932349569,3673946726832,3743371903408,3346880894578,3346964779649,3476361466288,3477587969953,3473108209844,3472772907194,3468748492980,3339107140005,3473293021604,3476613578938,3477335339188,3473044496564,3338611098225,3407356801664]
def finalGood (c n:Nat):Prop := Function.Injective (fun i:Fin 11=>perm 12 n ⟨i.val,by omega⟩) ∧ ∀ i j:Fin 11,core 12 c (perm 12 n ⟨i.val,by omega⟩) (perm 12 n ⟨j.val,by omega⟩)=true → FiveCore.mask i j=true
instance (c n:Nat):Decidable (finalGood c n):=by unfold finalGood;infer_instance
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final0: finalGood 2433305803228160 (finalMap 0) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final1: finalGood 7118272907445248 (finalMap 1) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final2: finalGood 7118410346397696 (finalMap 2) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final3: finalGood 7118410346398720 (finalMap 3) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final4: finalGood 7127240664417280 (finalMap 4) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final5: finalGood 7133648755622912 (finalMap 5) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final6: finalGood 7973864550433280 (finalMap 6) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final7: finalGood 11981532961440768 (finalMap 7) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final8: finalGood 81681636630463488 (finalMap 8) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final9: finalGood 82244775495074304 (finalMap 9) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final10: finalGood 84042270783308800 (finalMap 10) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final11: finalGood 84042339769648128 (finalMap 11) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final12: finalGood 84042340037033984 (finalMap 12) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final13: finalGood 84042340038082560 (finalMap 13) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final14: finalGood 84042340038083584 (finalMap 14) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final15: finalGood 84046703456420864 (finalMap 15) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final16: finalGood 84609653409841152 (finalMap 16) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final17: finalGood 84609653409842176 (finalMap 17) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final18: finalGood 93194622885430272 (finalMap 18) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final19: finalGood 93603658525049856 (finalMap 19) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final20: finalGood 93757572838327296 (finalMap 20) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final21: finalGood 111771971347808256 (finalMap 21) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final22: finalGood 111771971347809280 (finalMap 22) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final23: finalGood 149235768479974400 (finalMap 23) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final24: finalGood 165104899679323136 (finalMap 24) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final25: finalGood 167849280702251008 (finalMap 25) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final26: finalGood 167849280702252032 (finalMap 26) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final27: finalGood 235359294647698432 (finalMap 27) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final28: finalGood 312182146108490752 (finalMap 28) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final29: finalGood 327227871880807424 (finalMap 29) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final30: finalGood 327236667973305344 (finalMap 30) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final31: finalGood 599849572306781184 (finalMap 31) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final32: finalGood 618426920769683968 (finalMap 32) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final33: finalGood 1155790147758326784 (finalMap 33) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final34: finalGood 2317761732573922304 (finalMap 34) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final35: finalGood 2318324682526819328 (finalMap 35) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final36: finalGood 2327318687642551296 (finalMap 36) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final37: finalGood 2327327483735049216 (finalMap 37) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final38: finalGood 2469143592997749760 (finalMap 38) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final39: finalGood 2469152389090247680 (finalMap 39) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final40: finalGood 2604268065835451392 (finalMap 40) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final41: finalGood 2613270867043681280 (finalMap 41) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final42: finalGood 2631535949875642624 (finalMap 42) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final43: finalGood 2891935492033741824 (finalMap 43) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final44: finalGood 2901492447102370816 (finalMap 44) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final45: finalGood 4614273375513346560 (finalMap 45) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final46: finalGood 4621344824417845760 (finalMap 46) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final47: finalGood 4624167691740512256 (finalMap 47) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final48: finalGood 4624167691740513280 (finalMap 48) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final49: finalGood 4774995398303940608 (finalMap 49) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final50: finalGood 4774995398303941632 (finalMap 50) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final51: finalGood 5198341451200856576 (finalMap 51) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final52: finalGood 9230780580831953920 (finalMap 52) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final53: finalGood 11532083689220473856 (finalMap 53) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final54: finalGood 12106292083296568320 (finalMap 54) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final55: finalGood 12142285416736882944 (finalMap 55) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final56: finalGood 13837926698433643520 (finalMap 56) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final57: finalGood 18449181845741896704 (finalMap 57) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final58: finalGood 18454152617686728704 (finalMap 58) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final59: finalGood 18454152617686729728 (finalMap 59) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final60: finalGood 23058545137198301696 (finalMap 60) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final61: finalGood 23061298735288418304 (finalMap 61) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final62: finalGood 23061298735288419328 (finalMap 62) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final63: finalGood 23635507129365037568 (finalMap 63) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final64: finalGood 36900606420326548480 (finalMap 64) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final65: finalGood 36900890077012427776 (finalMap 65) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final66: finalGood 36900898873104925696 (finalMap 66) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final67: finalGood 36914480032073909248 (finalMap 67) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final68: finalGood 36975160987957068800 (finalMap 68) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final69: finalGood 36975169784049566720 (finalMap 69) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final70: finalGood 37186842256413557760 (finalMap 70) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final71: finalGood 37187396410273956864 (finalMap 71) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final72: finalGood 37201021554036703488 (finalMap 72) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final73: finalGood 37218473002592764160 (finalMap 73) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final74: finalGood 37475063836472247296 (finalMap 74) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final75: finalGood 39201909528715068416 (finalMap 75) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final76: finalGood 39201918324807566336 (finalMap 76) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final77: finalGood 39487896342732473344 (finalMap 77) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final78: finalGood 39523889676172787968 (finalMap 78) := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final79: finalGood 39776117922791162880 (finalMap 79) := by decide
end BEightForest
namespace BEightForest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem final_all (i:Fin 80):finalGood cores12[i.val]! (finalMap i) := by
  fin_cases i
  · exact final0
  · exact final1
  · exact final2
  · exact final3
  · exact final4
  · exact final5
  · exact final6
  · exact final7
  · exact final8
  · exact final9
  · exact final10
  · exact final11
  · exact final12
  · exact final13
  · exact final14
  · exact final15
  · exact final16
  · exact final17
  · exact final18
  · exact final19
  · exact final20
  · exact final21
  · exact final22
  · exact final23
  · exact final24
  · exact final25
  · exact final26
  · exact final27
  · exact final28
  · exact final29
  · exact final30
  · exact final31
  · exact final32
  · exact final33
  · exact final34
  · exact final35
  · exact final36
  · exact final37
  · exact final38
  · exact final39
  · exact final40
  · exact final41
  · exact final42
  · exact final43
  · exact final44
  · exact final45
  · exact final46
  · exact final47
  · exact final48
  · exact final49
  · exact final50
  · exact final51
  · exact final52
  · exact final53
  · exact final54
  · exact final55
  · exact final56
  · exact final57
  · exact final58
  · exact final59
  · exact final60
  · exact final61
  · exact final62
  · exact final63
  · exact final64
  · exact final65
  · exact final66
  · exact final67
  · exact final68
  · exact final69
  · exact final70
  · exact final71
  · exact final72
  · exact final73
  · exact final74
  · exact final75
  · exact final76
  · exact final77
  · exact final78
  · exact final79
end BEightForest
open Finset SimpleGraph
open scoped Classical
namespace BEightForest
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans2 (c:Nat) (hc:c∈cores1) (v:Fin 2) (hb:2-4≤branchNum (raw 2 c v.val)):
    ∃ cc∈cores2,∃ n,Function.Injective (perm 2 n) ∧
      ∀ i j,raw 2 c v.val (perm 2 n i) (perm 2 n j)=core 2 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 1:=⟨i.val,by simpa only [show cores1.length=1 by decide] using i.isLt⟩
  have he:cores1[j.val]! = c:=by
    rw [getElem!_pos cores1 i.val i.isLt]
    exact hi
  have hh:=all2 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans3 (c:Nat) (hc:c∈cores2) (v:Fin 3) (hb:3-4≤branchNum (raw 3 c v.val)):
    ∃ cc∈cores3,∃ n,Function.Injective (perm 3 n) ∧
      ∀ i j,raw 3 c v.val (perm 3 n i) (perm 3 n j)=core 3 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 2:=⟨i.val,by simpa only [show cores2.length=2 by decide] using i.isLt⟩
  have he:cores2[j.val]! = c:=by
    rw [getElem!_pos cores2 i.val i.isLt]
    exact hi
  have hh:=all3 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans4 (c:Nat) (hc:c∈cores3) (v:Fin 4) (hb:4-4≤branchNum (raw 4 c v.val)):
    ∃ cc∈cores4,∃ n,Function.Injective (perm 4 n) ∧
      ∀ i j,raw 4 c v.val (perm 4 n i) (perm 4 n j)=core 4 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 3:=⟨i.val,by simpa only [show cores3.length=3 by decide] using i.isLt⟩
  have he:cores3[j.val]! = c:=by
    rw [getElem!_pos cores3 i.val i.isLt]
    exact hi
  have hh:=all4 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans5 (c:Nat) (hc:c∈cores4) (v:Fin 5) (hb:5-4≤branchNum (raw 5 c v.val)):
    ∃ cc∈cores5,∃ n,Function.Injective (perm 5 n) ∧
      ∀ i j,raw 5 c v.val (perm 5 n i) (perm 5 n j)=core 5 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 6:=⟨i.val,by simpa only [show cores4.length=6 by decide] using i.isLt⟩
  have he:cores4[j.val]! = c:=by
    rw [getElem!_pos cores4 i.val i.isLt]
    exact hi
  have hh:=all5 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans6 (c:Nat) (hc:c∈cores5) (v:Fin 6) (hb:6-4≤branchNum (raw 6 c v.val)):
    ∃ cc∈cores6,∃ n,Function.Injective (perm 6 n) ∧
      ∀ i j,raw 6 c v.val (perm 6 n i) (perm 6 n j)=core 6 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 7:=⟨i.val,by simpa only [show cores5.length=7 by decide] using i.isLt⟩
  have he:cores5[j.val]! = c:=by
    rw [getElem!_pos cores5 i.val i.isLt]
    exact hi
  have hh:=all6 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans7 (c:Nat) (hc:c∈cores6) (v:Fin 7) (hb:7-4≤branchNum (raw 7 c v.val)):
    ∃ cc∈cores7,∃ n,Function.Injective (perm 7 n) ∧
      ∀ i j,raw 7 c v.val (perm 7 n i) (perm 7 n j)=core 7 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 10:=⟨i.val,by simpa only [show cores6.length=10 by decide] using i.isLt⟩
  have he:cores6[j.val]! = c:=by
    rw [getElem!_pos cores6 i.val i.isLt]
    exact hi
  have hh:=all7 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans8 (c:Nat) (hc:c∈cores7) (v:Fin 8) (hb:8-4≤branchNum (raw 8 c v.val)):
    ∃ cc∈cores8,∃ n,Function.Injective (perm 8 n) ∧
      ∀ i j,raw 8 c v.val (perm 8 n i) (perm 8 n j)=core 8 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 14:=⟨i.val,by simpa only [show cores7.length=14 by decide] using i.isLt⟩
  have he:cores7[j.val]! = c:=by
    rw [getElem!_pos cores7 i.val i.isLt]
    exact hi
  have hh:=all8 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans9 (c:Nat) (hc:c∈cores8) (v:Fin 9) (hb:9-4≤branchNum (raw 9 c v.val)):
    ∃ cc∈cores9,∃ n,Function.Injective (perm 9 n) ∧
      ∀ i j,raw 9 c v.val (perm 9 n i) (perm 9 n j)=core 9 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 21:=⟨i.val,by simpa only [show cores8.length=21 by decide] using i.isLt⟩
  have he:cores8[j.val]! = c:=by
    rw [getElem!_pos cores8 i.val i.isLt]
    exact hi
  have hh:=all9 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans10 (c:Nat) (hc:c∈cores9) (v:Fin 10) (hb:10-4≤branchNum (raw 10 c v.val)):
    ∃ cc∈cores10,∃ n,Function.Injective (perm 10 n) ∧
      ∀ i j,raw 10 c v.val (perm 10 n i) (perm 10 n j)=core 10 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 29:=⟨i.val,by simpa only [show cores9.length=29 by decide] using i.isLt⟩
  have he:cores9[j.val]! = c:=by
    rw [getElem!_pos cores9 i.val i.isLt]
    exact hi
  have hh:=all10 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans11 (c:Nat) (hc:c∈cores10) (v:Fin 11) (hb:11-4≤branchNum (raw 11 c v.val)):
    ∃ cc∈cores11,∃ n,Function.Injective (perm 11 n) ∧
      ∀ i j,raw 11 c v.val (perm 11 n i) (perm 11 n j)=core 11 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 42:=⟨i.val,by simpa only [show cores10.length=42 by decide] using i.isLt⟩
  have he:cores10[j.val]! = c:=by
    rw [getElem!_pos cores10 i.val i.isLt]
    exact hi
  have hh:=all11 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem trans12 (c:Nat) (hc:c∈cores11) (v:Fin 12) (hb:12-4≤branchNum (raw 12 c v.val)):
    ∃ cc∈cores12,∃ n,Function.Injective (perm 12 n) ∧
      ∀ i j,raw 12 c v.val (perm 12 n i) (perm 12 n j)=core 12 cc i j := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 58:=⟨i.val,by simpa only [show cores11.length=58 by decide] using i.isLt⟩
  have he:cores11[j.val]! = c:=by
    rw [getElem!_pos cores11 i.val i.isLt]
    exact hi
  have hh:=all12 j v
  rw [he] at hh
  rcases hh hb with ⟨hmem,hinj,hp⟩
  exact ⟨_,hmem,_,hinj,hp⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm1 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=1) (_:NoCycle C T) (_:1-4≤(T.filter (branch C T)).card):Normalized C T 1 cores1:=norm_one C T hT
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm2 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=2)
    (hn:NoCycle C T) (hb:2-4≤(T.filter (branch C T)).card):
    Normalized C T 2 cores2:=
  norm_step C T 1 cores1 cores2 hT hn hb (norm1 C) trans2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm3 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=3)
    (hn:NoCycle C T) (hb:3-4≤(T.filter (branch C T)).card):
    Normalized C T 3 cores3:=
  norm_step C T 2 cores2 cores3 hT hn hb (norm2 C) trans3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm4 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=4)
    (hn:NoCycle C T) (hb:4-4≤(T.filter (branch C T)).card):
    Normalized C T 4 cores4:=
  norm_step C T 3 cores3 cores4 hT hn hb (norm3 C) trans4
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm5 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=5)
    (hn:NoCycle C T) (hb:5-4≤(T.filter (branch C T)).card):
    Normalized C T 5 cores5:=
  norm_step C T 4 cores4 cores5 hT hn hb (norm4 C) trans5
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm6 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=6)
    (hn:NoCycle C T) (hb:6-4≤(T.filter (branch C T)).card):
    Normalized C T 6 cores6:=
  norm_step C T 5 cores5 cores6 hT hn hb (norm5 C) trans6
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm7 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=7)
    (hn:NoCycle C T) (hb:7-4≤(T.filter (branch C T)).card):
    Normalized C T 7 cores7:=
  norm_step C T 6 cores6 cores7 hT hn hb (norm6 C) trans7
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm8 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=8)
    (hn:NoCycle C T) (hb:8-4≤(T.filter (branch C T)).card):
    Normalized C T 8 cores8:=
  norm_step C T 7 cores7 cores8 hT hn hb (norm7 C) trans8
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm9 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=9)
    (hn:NoCycle C T) (hb:9-4≤(T.filter (branch C T)).card):
    Normalized C T 9 cores9:=
  norm_step C T 8 cores8 cores9 hT hn hb (norm8 C) trans9
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm10 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=10)
    (hn:NoCycle C T) (hb:10-4≤(T.filter (branch C T)).card):
    Normalized C T 10 cores10:=
  norm_step C T 9 cores9 cores10 hT hn hb (norm9 C) trans10
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm11 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=11)
    (hn:NoCycle C T) (hb:11-4≤(T.filter (branch C T)).card):
    Normalized C T 11 cores11:=
  norm_step C T 10 cores10 cores11 hT hn hb (norm10 C) trans11
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem norm12 (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=12)
    (hn:NoCycle C T) (hb:12-4≤(T.filter (branch C T)).card):
    Normalized C T 12 cores12:=
  norm_step C T 11 cores11 cores12 hT hn hb (norm11 C) trans12
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual_forest (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (hT:T.card=12)
    (hn:NoCycle C T) (hb:8≤(T.filter (branch C T)).card):
    TwoAttachment.target ⊑ Cᶜ := by
  obtain ⟨c,hc,x,hx,he⟩:=norm12 C T hT hn hb
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
  let j:Fin 80:=⟨i.val,by simpa only [show cores12.length=80 by decide] using i.isLt⟩
  have hh:cores12[j.val]! = c:=by
    rw [getElem!_pos cores12 i.val i.isLt]
    exact hi
  obtain ⟨h1,h2⟩:=hh ▸ final_all j
  exact SixCycle.lift_mask C x (core 12 c) _ h1 h2 (fun i j h=>(he i j).mpr h)
end BEightForest
open Finset SimpleGraph
open scoped Classical
namespace BEightForest
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem shortest_from_exists (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21))
    (hex:∃ k:Nat,3≤k ∧ k≤T.card ∧ ∃ x:Fin k ↪ Fin 21,
      (∀ i,x i∈T) ∧ ∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)):
    ∃ k:Nat,3≤k ∧ k≤T.card ∧ ∃ x:Fin k ↪ Fin 21,
      (∀ i,x i∈T) ∧
      (∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      ∀ i j:Fin k,C.Adj (x i) (x j)→(i.val+1)%k=j.val ∨ (j.val+1)%k=i.val := by
  classical
  let P (k:Nat):Prop := 3≤k ∧ k≤T.card ∧ ∃ x:Fin k ↪ Fin 21,
      (∀ i,x i∈T) ∧ ∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  change ∃ k,P k at hex
  let k:=Nat.find hex
  obtain ⟨hk,hT,x,hx,hedge⟩:=Nat.find_spec hex
  refine ⟨k,hk,hT,x,hx,hedge,?_⟩
  have horder (i j:Fin k) (hij:i<j) (ha:C.Adj (x i) (x j)):
      (i.val+1)%k=j.val ∨ (j.val+1)%k=i.val := by
    by_contra hh
    have hv:i.val<j.val:=hij
    have hi:i.val+1<k:=by omega
    have hgap:2≤j.val-i.val:=by
      by_contra! hg
      apply hh
      left
      rw [Nat.mod_eq_of_lt hi]
      omega
    have hgap':j.val-i.val+1<k:=by
      by_contra! hg
      have hz:i.val=0:=by omega
      have hj:j.val+1=k:=by omega
      exact hh (Or.inr (by rw [hj,Nat.mod_self,hz]))
    let r:=j.val-i.val+1
    let y:Fin r ↪ Fin 21:=⟨fun t=>x ⟨i.val+t.val,by have ht:=t.isLt;change t.val<j.val-i.val+1 at ht;omega⟩,by
      intro a b he
      have hh:=congrArg Fin.val (x.injective he)
      apply Fin.ext
      change i.val+a.val=i.val+b.val at hh
      omega⟩
    have hyr: P r:=by
      refine ⟨by change 3≤j.val-i.val+1;omega,by change j.val-i.val+1≤T.card;omega,y,fun t=>hx _,?_⟩
      intro t
      let a:Fin k:=⟨i.val+t.val,by have ht:=t.isLt;change t.val<j.val-i.val+1 at ht;omega⟩
      let b:Fin k:=⟨i.val+(t.val+1)%r,by
        have hh:=Nat.mod_lt (t.val+1) (Nat.zero_lt_of_lt t.isLt)
        change (t.val+1)%r<j.val-i.val+1 at hh
        omega⟩
      change C.Adj (x a) (x b)
      have ht:=t.isLt
      by_cases hs:t.val+1<r
      · have hlt:i.val+t.val+1<k:=by change j.val-i.val+1>t.val+1 at hs;omega
        have he : (⟨(a.val+1)%k,Nat.mod_lt _ (by omega)⟩:Fin k)=b := by
          apply Fin.ext
          change ((i.val+t.val)+1)%k=i.val+(t.val+1)%r
          rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hs]
          omega
        exact he ▸ hedge a
      · have he:t.val+1=r:=by omega
        have h1:a=j:=by
          apply Fin.ext
          change i.val+t.val=j.val
          change t.val+1=j.val-i.val+1 at he
          omega
        have h2:b=i:=by
          apply Fin.ext
          change i.val+(t.val+1)%r=i.val
          rw [he,Nat.mod_self,Nat.add_zero]
        rwa [h1,h2,adj_comm]
    exact (not_lt_of_ge (Nat.find_min' hex hyr)) hgap'
  intro i j ha
  rcases lt_trichotomy i j with h|rfl|h
  · exact horder i j h ha
  · exact (ha.ne rfl).elim
  · exact (horder j i h ha.symm).symm


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem shortest_of_not_nocycle (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21))
    (h:¬NoCycle C T):
    ∃ k:Nat,3≤k ∧ k≤T.card ∧ ∃ x:Fin k ↪ Fin 21,
      (∀ i,x i∈T) ∧
      (∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      ∀ i j:Fin k,C.Adj (x i) (x j)→(i.val+1)%k=j.val ∨ (j.val+1)%k=i.val := by
  classical
  unfold NoCycle at h
  push_neg at h
  obtain ⟨k,hk,x,hx,he⟩:=h
  let y:Fin k→T:=fun i=>⟨x i,hx i⟩
  have hi:Function.Injective y:=fun i j hij=>x.injective (congrArg Subtype.val hij)
  have hc:=Fintype.card_le_of_injective y hi
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  exact shortest_from_exists C T ⟨k,hk,hc,x,hx,he⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cycle_branch (C:SimpleGraph (Fin 21)) (T:Finset (Fin 21)) (k:Nat) (hk:3≤k)
    (x:Fin k ↪ Fin 21) (hx:∀ i,x i∈T)
    (he:∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩)):
    ∀ i:Fin k,branch C T (x i) := by
  intro i
  let a:Fin k:=⟨(i.val+k-1)%k,Nat.mod_lt _ (by omega)⟩
  let b:Fin k:=⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩
  have ha:⟨(a.val+1)%k,Nat.mod_lt _ (by omega)⟩=i:=by
    apply Fin.ext
    change (((i.val+k-1)%k)+1)%k=i.val
    by_cases hi:i.val=0
    · rw [hi,show 0+k-1=k-1 by omega,Nat.mod_eq_of_lt (show k-1<k by omega),show k-1+1=k by omega,Nat.mod_self]
    · have heq:i.val+k-1=k+(i.val-1):=by omega
      rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (show i.val-1<k by omega),show i.val-1+1=i.val by omega,Nat.mod_eq_of_lt i.isLt]
  have hne:a≠b:=by
    intro hh
    have h:=congrArg Fin.val hh
    change (i.val+k-1)%k=(i.val+1)%k at h
    by_cases hi:i.val=0
    · rw [hi,show 0+k-1=k-1 by omega,Nat.mod_eq_of_lt (show k-1<k by omega),show 0+1=1 by omega,Nat.mod_eq_of_lt (show 1<k by omega)] at h
      omega
    · have heq:i.val+k-1=k+(i.val-1):=by omega
      rw [heq,Nat.add_mod_left,Nat.mod_eq_of_lt (show i.val-1<k by omega)] at h
      by_cases hlt:i.val+1<k
      · rw [Nat.mod_eq_of_lt hlt] at h;omega
      · rw [show i.val+1=k by omega,Nat.mod_self] at h;omega
  have hprev:=he a
  rw [ha] at hprev
  exact ⟨x a,hx a,x b,hx b,x.injective.ne hne,hprev.symm,he i⟩
end BEightForest
open Finset
open scoped Classical
namespace BEightCycle

def rowSig (p:List Nat) (i:Nat):Nat :=
  p.foldl (fun s m=>2*s+(m.testBit i).toNat) 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem sig_append (p:List Nat) (m i:Nat) :
    rowSig (p++[m]) i=2*rowSig p i+(m.testBit i).toNat := by
  simp [rowSig,List.foldl_append]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem sig_eq_diff_false (p:List Nat) (i j:Nat)
    (h:rowSig p i=rowSig p j):rowDiff p i j=false := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m ih =>
    rw [sig_append,sig_append] at h
    have hbnd (b:Bool):b.toNat≤1:=by cases b <;> decide
    have he:rowSig l i=rowSig l j:=by
      have hi:=hbnd (m.testBit i)
      have hj:=hbnd (m.testBit j)
      omega
    have hb:(m.testBit i).toNat=(m.testBit j).toNat:=by omega
    have hb':m.testBit i=m.testBit j:=by
      cases hi:m.testBit i <;> cases hj:m.testBit j <;> simp_all
    unfold rowDiff at *
    simp [List.any_append,ih he,hb']

def rowState (k:Nat) (p:List Nat):List (Nat×Nat) :=
  (List.range k).map (fun i=>(cnt p i,rowSig p i))
def extendState (s:List (Nat×Nat)) (m:Nat):List (Nat×Nat) :=
  s.mapIdx (fun i z=>let b:=(m.testBit i).toNat; (z.1+b,2*z.2+b))
def fastFit (n:Nat) (s:List (Nat×Nat)):Bool :=
  s.all fun z=>decide (z.1≤4 ∧ 4≤z.1+n)
def openState (n:Nat) (z:Nat×Nat):Bool :=
  decide (z.1<4 ∧ 4<z.1+n)
def safePair (n:Nat) (a b:Nat×Nat):Bool :=
  openState n a && openState n b || decide (a.2≠b.2)
def fastCompat (n:Nat):List (Nat×Nat)→Bool
  | []=>true
  | a::l=>l.all (safePair n a) && fastCompat n l

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem extend_eq (k:Nat) (p:List Nat) (m:Nat):
    extendState (rowState k p) m=rowState k (p++[m]) := by
  apply List.ext_getElem
  · simp [extendState,rowState]
  · intro i hi hj
    have hk:i<k:=by simpa [extendState,rowState] using hi
    simp only [extendState,List.getElem_mapIdx,rowState,List.getElem_map,List.getElem_range]
    rw [sig_append,count_append]
    cases h:m.testBit i <;> simp [cnt,h]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem fastFit_completion (k:Nat) (p l:List Nat)
    (h:∀ i<k,cnt (p++l) i=4):fastFit l.length (rowState k p)=true := by
  unfold fastFit rowState
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz
  have hh:=h i (List.mem_range.mp hi)
  rw [count_append] at hh
  have hl:cnt l i≤l.length:=List.length_filter_le _ _
  exact decide_eq_true (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem fastCompat_of_pairwise (n:Nat) (s:List (Nat×Nat))
    (h:s.Pairwise (fun a b=>safePair n a b=true)) : fastCompat n s=true := by
  induction s with
  | nil=>rfl
  | cons a l ih=>
    obtain ⟨h1,h2⟩:=List.pairwise_cons.mp h
    simp [fastCompat,List.all_eq_true.mpr h1,ih h2]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem fastCompat_completion (k:Nat) (p l:List Nat)
    (hr:∀ i<k,cnt (p++l) i=4) (hd:distinctRows k (p++l)=true) :
    fastCompat l.length (rowState k p)=true := by
  apply fastCompat_of_pairwise
  unfold rowState
  apply List.pairwise_map.mpr
  have hp:=List.pairwise_lt_range (n:=k)
  apply List.Pairwise.imp_mem.mpr
  apply (List.Pairwise.imp_mem.mp hp).imp
  intro i j hij hi hj
  have hij:=hij hi hj
  have hcomp:=compatible_of_completion k p l hr hd
  have hiC:=List.all_eq_true.mp hcomp i hi
  have hjC:=List.all_eq_true.mp hcomp j hj
  by_cases he:rowSig p i=rowSig p j
  · have hfalse:=sig_eq_diff_false p i j he
    have hfalse':=sig_eq_diff_false p j i he.symm
    have hiOpen:openState l.length (cnt p i,rowSig p i)=true:=by
      by_contra hn
      have hff:openState l.length (cnt p i,rowSig p i)=false:=Bool.eq_false_iff.mpr hn
      unfold openState at hff
      change (decide (cnt p i<4 ∧ 4<cnt p i+l.length) || _)=true at hiC
      rw [hff,Bool.false_or] at hiC
      have hbad:=List.all_eq_true.mp hiC j hj
      simp [ne_of_lt hij,hfalse] at hbad
    have hjOpen:openState l.length (cnt p j,rowSig p j)=true:=by
      by_contra hn
      have hff:openState l.length (cnt p j,rowSig p j)=false:=Bool.eq_false_iff.mpr hn
      unfold openState at hff
      change (decide (cnt p j<4 ∧ 4<cnt p j+l.length) || _)=true at hjC
      rw [hff,Bool.false_or] at hjC
      have hbad:=List.all_eq_true.mp hjC i hi
      simp [(ne_of_lt hij).symm,hfalse'] at hbad
    simp [safePair,hiOpen,hjOpen]
  · simp [safePair,he]

def ordered (a b:Nat×Nat):Bool :=
  decide (a.2<b.2 ∨ (a.2=b.2 ∧ a.1≤b.1))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem ordered_cost (k a b:Nat) (h:before k a b):ordered (a,cost k a) (b,cost k b)=true :=
  decide_eq_true h

def genFast (k:Nat) : List (Nat×Nat)→Nat→Nat→List Nat→List (Nat×Nat)→List (List Nat)
  | _,0,d,p,s=> if d=0 && fastFit 0 s && distinctRows k p then [p] else []
  | ms,n+1,d,p,s=>
    (ms.filter (fun z=>
      decide (z.2*(n+1)≤d) &&
      fastFit n (extendState s z.1) &&
      fastCompat n (extendState s z.1))).flatMap fun z=>
      genFast k (ms.filter (ordered z)) n (d-z.2) (p++[z.1]) (extendState s z.1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem genFast_complete (k:Nat) (ms:List (Nat×Nat)) (l p:List Nat) (d:Nat)
    (hm:∀ a∈l,(a,cost k a)∈ms)
    (hs:l.Pairwise (before k))
    (hd:d=(l.map (cost k)).sum)
    (hrow:∀ i<k,cnt (p++l) i=4)
    (hdis:distinctRows k (p++l)=true) :
    p++l∈genFast k ms l.length d p (rowState k p) := by
  induction l generalizing p d ms with
  | nil=>
    have hd':d=0:=by simpa using hd
    have hf:=fastFit_completion k p [] hrow
    change fastFit 0 (rowState k p)=true at hf
    simpa [genFast,hd',hf] using (show distinctRows k p=true by simpa using hdis)
  | cons a l ih=>
    have hma:=hm a (by simp)
    have hsort:=List.pairwise_cons.mp hs
    have hd':d=cost k a+(l.map (cost k)).sum:=by simpa using hd
    have hcost : cost k a*(l.length+1)≤d:=by
      have hh:=sum_lower l k a (fun b hb=>before_cost k a b (hsort.1 b hb))
      rw [Nat.mul_succ]
      omega
    have hr':∀ i<k,cnt ((p++[a])++l) i=4:=by simpa [List.append_assoc] using hrow
    have hd'':distinctRows k ((p++[a])++l)=true:=by simpa [List.append_assoc] using hdis
    have hf:fastFit l.length (extendState (rowState k p) a)=true:=by
      rw [extend_eq]
      exact fastFit_completion k (p++[a]) l hr'
    have hc:fastCompat l.length (extendState (rowState k p) a)=true:=by
      rw [extend_eq]
      exact fastCompat_completion k (p++[a]) l hr' hd''
    have hh: (p++[a])++l∈genFast k (ms.filter (ordered (a,cost k a))) l.length (d-cost k a) (p++[a]) (rowState k (p++[a])):=by
      apply ih
      · intro b hb
        exact List.mem_filter.mpr ⟨hm b (by simp [hb]),ordered_cost k a b (hsort.1 b hb)⟩
      · exact hsort.2
      · omega
      · exact hr'
      · exact hd''
    simp only [List.length_cons,genFast,List.mem_flatMap,List.mem_filter]
    refine ⟨(a,cost k a),⟨hma,by simp [hcost,hf,hc]⟩,?_⟩
    rw [extend_eq]
    simpa [List.append_assoc] using hh

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def dataExpected (k d:Nat):List (Nat×Nat) :=
  ((masks k).filter (fun m=>decide (cost k m≤d))).map (fun m=>(m,cost k m))
def data10 : List (Nat×Nat) := [(0,5),(1,4),(2,4),(4,4),(5,3),(8,4),(9,3),(10,3),(16,4),(17,3),(18,3),(20,3),(21,2),(32,4),(33,3),(34,3),(36,3),(37,2),(40,3),(41,2),(42,2),(64,4),(65,3),(66,3),(68,3),(69,2),(72,3),(73,2),(74,2),(80,3),(81,2),(82,2),(84,2),(85,1),(128,4),(129,3),(130,3),(132,3),(133,2),(136,3),(137,2),(138,2),(144,3),(145,2),(146,2),(148,2),(149,1),(160,3),(161,2),(162,2),(164,2),(165,1),(168,2),(169,1),(170,1),(256,4),(257,3),(258,3),(260,3),(261,2),(264,3),(265,2),(266,2),(272,3),(273,2),(274,2),(276,2),(277,1),(288,3),(289,2),(290,2),(292,2),(293,1),(296,2),(297,1),(298,1),(320,3),(321,2),(322,2),(324,2),(325,1),(328,2),(329,1),(330,1),(336,2),(337,1),(338,1),(340,1),(341,0),(512,4),(514,3),(516,3),(520,3),(522,2),(528,3),(530,2),(532,2),(544,3),(546,2),(548,2),(552,2),(554,1),(576,3),(578,2),(580,2),(584,2),(586,1),(592,2),(594,1),(596,1),(640,3),(642,2),(644,2),(648,2),(650,1),(656,2),(658,1),(660,1),(672,2),(674,1),(676,1),(680,1),(682,0)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem data_eq10 : data10=dataExpected 10 5 := by decide
def data11 : List (Nat×Nat) := [(85,1),(149,1),(165,1),(169,1),(170,1),(277,1),(293,1),(297,1),(298,1),(325,1),(329,1),(330,1),(337,1),(338,1),(340,1),(341,0),(533,1),(549,1),(553,1),(554,1),(581,1),(585,1),(586,1),(593,1),(594,1),(596,1),(597,0),(645,1),(649,1),(650,1),(657,1),(658,1),(660,1),(661,0),(673,1),(674,1),(676,1),(677,0),(680,1),(681,0),(682,0),(1066,1),(1098,1),(1106,1),(1108,1),(1162,1),(1170,1),(1172,1),(1186,1),(1188,1),(1192,1),(1194,0),(1290,1),(1298,1),(1300,1),(1314,1),(1316,1),(1320,1),(1322,0),(1346,1),(1348,1),(1352,1),(1354,0),(1360,1),(1362,0),(1364,0)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem data_eq11 : data11=dataExpected 11 1 := by decide
def data12 : List (Nat×Nat) := [(0,6),(1,5),(2,5),(4,5),(5,4),(8,5),(9,4),(10,4),(16,5),(17,4),(18,4),(20,4),(21,3),(32,5),(33,4),(34,4),(36,4),(37,3),(40,4),(41,3),(42,3),(64,5),(65,4),(66,4),(68,4),(69,3),(72,4),(73,3),(74,3),(80,4),(81,3),(82,3),(84,3),(85,2),(128,5),(129,4),(130,4),(132,4),(133,3),(136,4),(137,3),(138,3),(144,4),(145,3),(146,3),(148,3),(149,2),(160,4),(161,3),(162,3),(164,3),(165,2),(168,3),(169,2),(170,2),(256,5),(257,4),(258,4),(260,4),(261,3),(264,4),(265,3),(266,3),(272,4),(273,3),(274,3),(276,3),(277,2),(288,4),(289,3),(290,3),(292,3),(293,2),(296,3),(297,2),(298,2),(320,4),(321,3),(322,3),(324,3),(325,2),(328,3),(329,2),(330,2),(336,3),(337,2),(338,2),(340,2),(341,1),(512,5),(513,4),(514,4),(516,4),(517,3),(520,4),(521,3),(522,3),(528,4),(529,3),(530,3),(532,3),(533,2),(544,4),(545,3),(546,3),(548,3),(549,2),(552,3),(553,2),(554,2),(576,4),(577,3),(578,3),(580,3),(581,2),(584,3),(585,2),(586,2),(592,3),(593,2),(594,2),(596,2),(597,1),(640,4),(641,3),(642,3),(644,3),(645,2),(648,3),(649,2),(650,2),(656,3),(657,2),(658,2),(660,2),(661,1),(672,3),(673,2),(674,2),(676,2),(677,1),(680,2),(681,1),(682,1),(1024,5),(1025,4),(1026,4),(1028,4),(1029,3),(1032,4),(1033,3),(1034,3),(1040,4),(1041,3),(1042,3),(1044,3),(1045,2),(1056,4),(1057,3),(1058,3),(1060,3),(1061,2),(1064,3),(1065,2),(1066,2),(1088,4),(1089,3),(1090,3),(1092,3),(1093,2),(1096,3),(1097,2),(1098,2),(1104,3),(1105,2),(1106,2),(1108,2),(1109,1),(1152,4),(1153,3),(1154,3),(1156,3),(1157,2),(1160,3),(1161,2),(1162,2),(1168,3),(1169,2),(1170,2),(1172,2),(1173,1),(1184,3),(1185,2),(1186,2),(1188,2),(1189,1),(1192,2),(1193,1),(1194,1),(1280,4),(1281,3),(1282,3),(1284,3),(1285,2),(1288,3),(1289,2),(1290,2),(1296,3),(1297,2),(1298,2),(1300,2),(1301,1),(1312,3),(1313,2),(1314,2),(1316,2),(1317,1),(1320,2),(1321,1),(1322,1),(1344,3),(1345,2),(1346,2),(1348,2),(1349,1),(1352,2),(1353,1),(1354,1),(1360,2),(1361,1),(1362,1),(1364,1),(1365,0),(2048,5),(2050,4),(2052,4),(2056,4),(2058,3),(2064,4),(2066,3),(2068,3),(2080,4),(2082,3),(2084,3),(2088,3),(2090,2),(2112,4),(2114,3),(2116,3),(2120,3),(2122,2),(2128,3),(2130,2),(2132,2),(2176,4),(2178,3),(2180,3),(2184,3),(2186,2),(2192,3),(2194,2),(2196,2),(2208,3),(2210,2),(2212,2),(2216,2),(2218,1),(2304,4),(2306,3),(2308,3),(2312,3),(2314,2),(2320,3),(2322,2),(2324,2),(2336,3),(2338,2),(2340,2),(2344,2),(2346,1),(2368,3),(2370,2),(2372,2),(2376,2),(2378,1),(2384,2),(2386,1),(2388,1),(2560,4),(2562,3),(2564,3),(2568,3),(2570,2),(2576,3),(2578,2),(2580,2),(2592,3),(2594,2),(2596,2),(2600,2),(2602,1),(2624,3),(2626,2),(2628,2),(2632,2),(2634,1),(2640,2),(2642,1),(2644,1),(2688,3),(2690,2),(2692,2),(2696,2),(2698,1),(2704,2),(2706,1),(2708,1),(2720,2),(2722,1),(2724,1),(2728,1),(2730,0)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem data_eq12 : data12=dataExpected 12 6 := by decide

def lowData (ms:List (Nat×Nat)) (bound:Nat):List (Nat×Nat) :=
  ms.filter (fun z=>decide (1≤z.2 ∧ z.2≤bound))
def alternating (k a:Nat):Nat :=
  ((List.range k).filter (fun i=>decide (i%2=a))).foldl (fun s i=>s+2^i) 0
def preCols (k a b:Nat):List Nat :=
  List.replicate a (alternating k 0) ++ List.replicate b (alternating k 1)
def prefixGate (k d a b:Nat):Bool :=
  decide (a+b≤9 ∧ 9-a-b≤d) &&
    fastFit (9-a-b) (rowState k (preCols k a b)) &&
    fastCompat (9-a-b) (rowState k (preCols k a b))
def prefixFastListed (k d a b:Nat) (data:List (Nat×Nat)) (rr:List (List Nat×Nat)):Prop :=
  prefixGate k d a b=true →
  (genFast k (lowData data (d+1-(9-a-b))) (9-a-b) d (preCols k a b) (rowState k (preCols k a b))).all
      (fun l=>decide (l ∈ rr.map Prod.fst))=true
instance (k d a b:Nat) (data:List (Nat×Nat)) (rr:List (List Nat×Nat)):
    Decidable (prefixFastListed k d a b data rr):=by unfold prefixFastListed;infer_instance
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle

def stepChoices (k n d:Nat) (p:List Nat) (ms:List (Nat×Nat)):List (Nat×Nat) :=
  ms.filter (fun z=>decide (z.2*n≤d) &&
    fastFit (n-1) (extendState (rowState k p) z.1) &&
    fastCompat (n-1) (extendState (rowState k p) z.1))

def subtreeListed (k n d:Nat) (p:List Nat) (ms:List (Nat×Nat))
    (rows:List (List Nat×Nat)):Prop :=
  (genFast k ms n d p (rowState k p)).all
    (fun l=>decide (l∈rows.map Prod.fst))=true

instance (k n d:Nat) (p:List Nat) (ms:List (Nat×Nat)) (rows:List (List Nat×Nat)):
    Decidable (subtreeListed k n d p ms rows):=by unfold subtreeListed;infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem subtree_step (k n d:Nat) (p:List Nat) (ms:List (Nat×Nat))
    (rows:List (List Nat×Nat)) (h:∀ z∈stepChoices k (n+1) d p ms,
      subtreeListed k n (d-z.2) (p++[z.1]) (ms.filter (ordered z)) rows):
    subtreeListed k (n+1) d p ms rows := by
  unfold subtreeListed
  apply List.all_eq_true.mpr
  intro l hl
  simp only [genFast,List.mem_flatMap] at hl
  obtain ⟨z,hz,hl⟩:=hl
  have hh:=h z (by simpa only [stepChoices,Nat.add_sub_cancel] using hz)
  rw [extend_eq] at hl
  exact List.all_eq_true.mp hh l hl

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem split_even (k A B:Nat) (m:List Nat)
    (hA:cost k A=0) (hB:cost k B=0) (hAB:A<B)
    (hm:∀ z∈m,cost k z=0→z=A∨z=B)
    (hs:m.Pairwise (before k)):
    ∃ a b l,m=List.replicate a A++List.replicate b B++l ∧ ∀ z∈l,0<cost k z := by
  induction m with
  | nil=>exact ⟨0,0,[],rfl,by simp⟩
  | cons v m ih=>
    have hsort:=List.pairwise_cons.mp hs
    by_cases hv:cost k v=0
    · obtain ⟨a,b,l,he,hl⟩:=ih (fun z hz=>hm z (by simp [hz])) hsort.2
      rcases hm v (by simp) hv with rfl|rfl
      · exact ⟨a+1,b,l,by simp [List.replicate_succ,he],hl⟩
      · have ha:a=0:=by
          by_contra hn
          have hpos:0<a:=by omega
          have hmem:A∈m:=by rw [he];simp [hpos.ne']
          have hba:=hsort.1 A hmem
          unfold before at hba
          rw [hA,hB] at hba
          omega
        subst a
        exact ⟨0,b+1,l,by simp [List.replicate_succ,he],hl⟩
    · refine ⟨0,0,v::m,rfl,?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|hz
      · omega
      · have h:=before_cost k v z (hsort.1 z hz)
        omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem low_sum_bound (k:Nat) (l:List Nat)
    (h:∀ z∈l,1≤cost k z):l.length≤(l.map (cost k)).sum := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have ha:=h a (by simp)
    have hh:=ih (fun z hz=>h z (by simp [hz]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem low_single_bound (k:Nat) (l:List Nat) (v:Nat)
    (h:∀ z∈l,1≤cost k z) (hv:v∈l):
    cost k v+l.length≤(l.map (cost k)).sum+1:=by
  induction l with
  | nil=>simp at hv
  | cons a l ih=>
    have ha:=h a (by simp)
    have hl:∀ z∈l,1≤cost k z:=fun z hz=>h z (by simp [hz])
    simp only [List.mem_cons] at hv
    rcases hv with rfl|hv
    · have hh:=low_sum_bound k l hl
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
    · have hh:=ih hl hv
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem zero_cost_even_cover (k d:Nat) (hd:d=9*(k/2)-4*k)
    (data:List (Nat×Nat)) (hdata:data=dataExpected k d)
    (rr:List (List Nat×Nat)) (hcert:certified k rr)
    (hA:cost k (alternating k 0)=0) (hB:cost k (alternating k 1)=0)
    (hAB:alternating k 0<alternating k 1)
    (ha0:(alternating k 0).testBit 0=true) (hb1:(alternating k 1).testBit 1=true)
    (hk:2≤k)
    (hzero:∀ z,maskOK k z=true→cost k z=0→z=alternating k 0∨z=alternating k 1)
    (hall:∀ (a b:Fin 5),prefixFastListed k d a.val b.val data rr)
    (m:List Nat) (hm9:m.length=9)
    (hm:∀ z∈m,maskOK k z=true) (hs:m.Pairwise (before k))
    (hr:∀ i<k,cnt m i=4) (hdis:distinctRows k m=true):
    ∃ n,good k m n := by
  have hw:∀ z∈m,weight k z≤k/2:=by
    intro z hz
    have hh:=hm z hz
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.2
  have hsum:d=(m.map (cost k)).sum:=hd.trans (total_cost k m hm9 hw hr).symm
  obtain ⟨a,b,l,he,hl⟩:=split_even k _ _ m hA hB hAB (fun z hz h=>hzero z (hm z hz) h) hs
  let p:=preCols k a b
  have hep:m=p++l:=he
  have hlen:p.length=a+b:=by simp [p,preCols]
  have hlenl:l.length=9-a-b:=by
    rw [hep,List.length_append,hlen] at hm9
    omega
  have hab:a+b≤9:=by rw [hep,List.length_append,hlen] at hm9;omega
  have hca:cnt (List.replicate a (alternating k 0)) 0=a:=by unfold cnt; rw [List.filter_replicate]; simp [ha0]
  have hcb:cnt (List.replicate b (alternating k 1)) 1=b:=by unfold cnt; rw [List.filter_replicate]; simp [hb1]
  have ha:a≤4:=by
    have hh:=hr 0 (by omega)
    rw [he,count_append,count_append,hca] at hh
    omega
  have hb:b≤4:=by
    have hh:=hr 1 (by omega)
    rw [he,count_append,count_append,hcb] at hh
    omega
  have hsuml:d=(l.map (cost k)).sum:=by
    rw [he,List.map_append,List.map_append,List.sum_append,List.sum_append] at hsum
    simp [List.map_replicate,hA,hB] at hsum
    exact hsum
  have hl1:∀ z∈l,1≤cost k z:=fun z hz=>hl z hz
  have hnd:=low_sum_bound k l hl1
  have hrows:∀ i<k,cnt (p++l) i=4:=hep ▸ hr
  have hdist:distinctRows k (p++l)=true:=hep ▸ hdis
  have hfit:=fastFit_completion k p l hrows
  have hcompat:=fastCompat_completion k p l hrows hdist
  have hgate:prefixGate k d a b=true:=by
    unfold prefixGate
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨hab,by omega⟩,?_⟩,?_⟩ <;> rw [←hlenl]
    · exact hfit
    · exact hcompat
  have hmdata:∀ z∈l,(z,cost k z)∈lowData data (d+1-(9-a-b)):=by
    intro z hz
    apply List.mem_filter.mpr
    have hh:=hm z (hep ▸ List.mem_append_right p hz)
    have hhh:=hh
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hhh
    have hbound:=low_single_bound k l z hl1 hz
    have hcost:cost k z≤d+1-(9-a-b):=by omega
    refine ⟨?_,decide_eq_true ⟨hl1 z hz,hcost⟩⟩
    rw [hdata,dataExpected]
    apply List.mem_map.mpr
    exact ⟨z,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hhh.1.1,hh⟩,decide_eq_true (by omega)⟩,rfl⟩
  have hsl:l.Pairwise (before k):= (List.pairwise_append.mp (hep ▸ hs)).2.1
  have hgen:=genFast_complete k _ l p d hmdata hsl hsuml hrows hdist
  have hlisted:=hall ⟨a,by omega⟩ ⟨b,by omega⟩ hgate
  rw [hlenl] at hgen
  have hmem:=List.all_eq_true.mp hlisted (p++l) hgen
  exact lookup_good k rr m hcert (hep.symm ▸ of_decide_eq_true hmem)

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def p0:List Nat := preCols 10 1 3
def ms0:List (Nat×Nat) := lowData data10 1
def p1:List Nat := preCols 10 2 2
def ms1:List (Nat×Nat) := lowData data10 1
def p2:List Nat := p1++[85]
def ms2:List (Nat×Nat) := ms1.filter (ordered (85,1))
def p3:List Nat := p1++[149]
def ms3:List (Nat×Nat) := ms1.filter (ordered (149,1))
def p4:List Nat := p1++[165]
def ms4:List (Nat×Nat) := ms1.filter (ordered (165,1))
def p5:List Nat := p1++[169]
def ms5:List (Nat×Nat) := ms1.filter (ordered (169,1))
def p6:List Nat := p1++[170]
def ms6:List (Nat×Nat) := ms1.filter (ordered (170,1))
def p7:List Nat := p1++[277]
def ms7:List (Nat×Nat) := ms1.filter (ordered (277,1))
def p8:List Nat := p1++[293]
def ms8:List (Nat×Nat) := ms1.filter (ordered (293,1))
def p9:List Nat := p1++[297]
def ms9:List (Nat×Nat) := ms1.filter (ordered (297,1))
def p10:List Nat := p1++[298]
def ms10:List (Nat×Nat) := ms1.filter (ordered (298,1))
def p11:List Nat := p1++[325]
def ms11:List (Nat×Nat) := ms1.filter (ordered (325,1))
def p12:List Nat := p1++[329]
def ms12:List (Nat×Nat) := ms1.filter (ordered (329,1))
def p13:List Nat := p1++[330]
def ms13:List (Nat×Nat) := ms1.filter (ordered (330,1))
def p14:List Nat := p1++[337]
def ms14:List (Nat×Nat) := ms1.filter (ordered (337,1))
def p15:List Nat := p1++[338]
def ms15:List (Nat×Nat) := ms1.filter (ordered (338,1))
def p16:List Nat := p1++[340]
def ms16:List (Nat×Nat) := ms1.filter (ordered (340,1))
def p17:List Nat := p1++[554]
def ms17:List (Nat×Nat) := ms1.filter (ordered (554,1))
def p18:List Nat := p1++[586]
def ms18:List (Nat×Nat) := ms1.filter (ordered (586,1))
def p19:List Nat := p1++[594]
def ms19:List (Nat×Nat) := ms1.filter (ordered (594,1))
def p20:List Nat := p1++[596]
def ms20:List (Nat×Nat) := ms1.filter (ordered (596,1))
def p21:List Nat := p1++[650]
def ms21:List (Nat×Nat) := ms1.filter (ordered (650,1))
def p22:List Nat := p1++[658]
def ms22:List (Nat×Nat) := ms1.filter (ordered (658,1))
def p23:List Nat := p1++[660]
def ms23:List (Nat×Nat) := ms1.filter (ordered (660,1))
def p24:List Nat := p1++[674]
def ms24:List (Nat×Nat) := ms1.filter (ordered (674,1))
def p25:List Nat := p1++[676]
def ms25:List (Nat×Nat) := ms1.filter (ordered (676,1))
def p26:List Nat := p1++[680]
def ms26:List (Nat×Nat) := ms1.filter (ordered (680,1))
def p27:List Nat := preCols 10 2 3
def ms27:List (Nat×Nat) := lowData data10 2
def p28:List Nat := preCols 10 3 1
def ms28:List (Nat×Nat) := lowData data10 1
def p29:List Nat := preCols 10 3 2
def ms29:List (Nat×Nat) := lowData data10 2
def p30:List Nat := preCols 10 3 3
def ms30:List (Nat×Nat) := lowData data10 3
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem subtest : subtreeListed 10 4 4 (preCols 10 2 2++[165]) ((lowData data10 1).filter (ordered (165,1))) keyRows10 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub0 : subtreeListed 10 5 5 p0 ms0 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub2 : subtreeListed 10 4 4 p2 ms2 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub3 : subtreeListed 10 4 4 p3 ms3 keyRows10 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub4 : subtreeListed 10 4 4 p4 ms4 keyRows10 := subtest
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub5 : subtreeListed 10 4 4 p5 ms5 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub6 : subtreeListed 10 4 4 p6 ms6 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub7 : subtreeListed 10 4 4 p7 ms7 keyRows10 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub8 : subtreeListed 10 4 4 p8 ms8 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub9 : subtreeListed 10 4 4 p9 ms9 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub10 : subtreeListed 10 4 4 p10 ms10 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub11 : subtreeListed 10 4 4 p11 ms11 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub12 : subtreeListed 10 4 4 p12 ms12 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub13 : subtreeListed 10 4 4 p13 ms13 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub14 : subtreeListed 10 4 4 p14 ms14 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub15 : subtreeListed 10 4 4 p15 ms15 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub16 : subtreeListed 10 4 4 p16 ms16 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub17 : subtreeListed 10 4 4 p17 ms17 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub18 : subtreeListed 10 4 4 p18 ms18 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub19 : subtreeListed 10 4 4 p19 ms19 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub20 : subtreeListed 10 4 4 p20 ms20 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub21 : subtreeListed 10 4 4 p21 ms21 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub22 : subtreeListed 10 4 4 p22 ms22 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub23 : subtreeListed 10 4 4 p23 ms23 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub24 : subtreeListed 10 4 4 p24 ms24 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub25 : subtreeListed 10 4 4 p25 ms25 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub26 : subtreeListed 10 4 4 p26 ms26 keyRows10 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub27 : subtreeListed 10 4 5 p27 ms27 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub28 : subtreeListed 10 5 5 p28 ms28 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub29 : subtreeListed 10 4 5 p29 ms29 keyRows10 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub30 : subtreeListed 10 3 5 p30 ms30 keyRows10 := by decide
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub1 : subtreeListed 10 5 5 p1 ms1 keyRows10 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 10 5 5 p1 ms1 = [(85,1),(149,1),(165,1),(169,1),(170,1),(277,1),(293,1),(297,1),(298,1),(325,1),(329,1),(330,1),(337,1),(338,1),(340,1),(554,1),(586,1),(594,1),(596,1),(650,1),(658,1),(660,1),(674,1),(676,1),(680,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub2
  · exact sub3
  · exact sub4
  · exact sub5
  · exact sub6
  · exact sub7
  · exact sub8
  · exact sub9
  · exact sub10
  · exact sub11
  · exact sub12
  · exact sub13
  · exact sub14
  · exact sub15
  · exact sub16
  · exact sub17
  · exact sub18
  · exact sub19
  · exact sub20
  · exact sub21
  · exact sub22
  · exact sub23
  · exact sub24
  · exact sub25
  · exact sub26
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem prefix_all10 (a b:Fin 5) : prefixFastListed 10 5 a.val b.val data10 keyRows10 := by
  fin_cases a <;> fin_cases b
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro _; exact sub0
  · decide
  · decide
  · decide
  · intro _; exact sub1
  · intro _; exact sub27
  · decide
  · decide
  · intro _; exact sub28
  · intro _; exact sub29
  · intro _; exact sub30
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem zero_from_data (k d:Nat) (data:List (Nat×Nat)) (he:data=dataExpected k d)
    (h:(data.filter (fun z=>decide (z.2=0))).all
        (fun z=>decide (z.1=alternating k 0∨z.1=alternating k 1))=true)
    (z:Nat) (hz:maskOK k z=true) (hc:cost k z=0) :
    z=alternating k 0∨z=alternating k 1 := by
  have hm:(z,cost k z)∈data:=by
    rw [he,dataExpected]
    have hh:=hz
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hh.1.1,hz⟩,
      decide_eq_true (by omega)⟩,rfl⟩
  have hf:(z,cost k z)∈data.filter (fun z=>decide (z.2=0)):=List.mem_filter.mpr ⟨hm,decide_eq_true hc⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hf)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem zero10 : ∀ z,maskOK 10 z=true→cost 10 z=0→z=alternating 10 0∨z=alternating 10 1 :=
  zero_from_data 10 5 data10 data_eq10 (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cover10 : ∀ m:List Nat,m.length=9→
      (∀ a∈m,maskOK 10 a=true)→m.Pairwise (before 10)→
      (∀ i<10,cnt m i=4)→distinctRows 10 m=true→∃ n,good 10 m n :=
  zero_cost_even_cover 10 5 rfl data10 data_eq10 keyRows10 keyCheck10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) zero10 prefix_all10

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual10 (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin 10 ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i,C.Adj (x i) (x (i+1)))
    (hchord:∀ i j:Fin 10,C.Adj (x i) (x j)→(i.val+1)%10=j.val ∨ (j.val+1)%10=i.val) :
    TwoAttachment.target ⊑ Cᶜ :=
  actual_cycle 10 (by decide) C ht S hS hI hg x hx hc hedge hchord cover10

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def p720:List Nat := []
def ms720:List (Nat×Nat) := data11
def p721:List Nat := p720++[341]
def ms721:List (Nat×Nat) := ms720.filter (ordered (341,0))
def p722:List Nat := p721++[341]
def ms722:List (Nat×Nat) := ms721.filter (ordered (341,0))
def p723:List Nat := p722++[341]
def ms723:List (Nat×Nat) := ms722.filter (ordered (341,0))
def p724:List Nat := p722++[597]
def ms724:List (Nat×Nat) := ms722.filter (ordered (597,0))
def p725:List Nat := p722++[661]
def ms725:List (Nat×Nat) := ms722.filter (ordered (661,0))
def p726:List Nat := p722++[677]
def ms726:List (Nat×Nat) := ms722.filter (ordered (677,0))
def p727:List Nat := p722++[681]
def ms727:List (Nat×Nat) := ms722.filter (ordered (681,0))
def p728:List Nat := p722++[682]
def ms728:List (Nat×Nat) := ms722.filter (ordered (682,0))
def p729:List Nat := p722++[1194]
def ms729:List (Nat×Nat) := ms722.filter (ordered (1194,0))
def p730:List Nat := p722++[1322]
def ms730:List (Nat×Nat) := ms722.filter (ordered (1322,0))
def p731:List Nat := p722++[1354]
def ms731:List (Nat×Nat) := ms722.filter (ordered (1354,0))
def p732:List Nat := p722++[1362]
def ms732:List (Nat×Nat) := ms722.filter (ordered (1362,0))
def p733:List Nat := p722++[1364]
def ms733:List (Nat×Nat) := ms722.filter (ordered (1364,0))
def p734:List Nat := p721++[597]
def ms734:List (Nat×Nat) := ms721.filter (ordered (597,0))
def p735:List Nat := p734++[597]
def ms735:List (Nat×Nat) := ms734.filter (ordered (597,0))
def p736:List Nat := p734++[661]
def ms736:List (Nat×Nat) := ms734.filter (ordered (661,0))
def p737:List Nat := p734++[677]
def ms737:List (Nat×Nat) := ms734.filter (ordered (677,0))
def p738:List Nat := p734++[681]
def ms738:List (Nat×Nat) := ms734.filter (ordered (681,0))
def p739:List Nat := p734++[682]
def ms739:List (Nat×Nat) := ms734.filter (ordered (682,0))
def p740:List Nat := p734++[1194]
def ms740:List (Nat×Nat) := ms734.filter (ordered (1194,0))
def p741:List Nat := p734++[1322]
def ms741:List (Nat×Nat) := ms734.filter (ordered (1322,0))
def p742:List Nat := p734++[1354]
def ms742:List (Nat×Nat) := ms734.filter (ordered (1354,0))
def p743:List Nat := p734++[1362]
def ms743:List (Nat×Nat) := ms734.filter (ordered (1362,0))
def p744:List Nat := p734++[1364]
def ms744:List (Nat×Nat) := ms734.filter (ordered (1364,0))
def p745:List Nat := p721++[661]
def ms745:List (Nat×Nat) := ms721.filter (ordered (661,0))
def p746:List Nat := p745++[661]
def ms746:List (Nat×Nat) := ms745.filter (ordered (661,0))
def p747:List Nat := p745++[677]
def ms747:List (Nat×Nat) := ms745.filter (ordered (677,0))
def p748:List Nat := p745++[681]
def ms748:List (Nat×Nat) := ms745.filter (ordered (681,0))
def p749:List Nat := p745++[682]
def ms749:List (Nat×Nat) := ms745.filter (ordered (682,0))
def p750:List Nat := p745++[1194]
def ms750:List (Nat×Nat) := ms745.filter (ordered (1194,0))
def p751:List Nat := p745++[1322]
def ms751:List (Nat×Nat) := ms745.filter (ordered (1322,0))
def p752:List Nat := p745++[1354]
def ms752:List (Nat×Nat) := ms745.filter (ordered (1354,0))
def p753:List Nat := p745++[1362]
def ms753:List (Nat×Nat) := ms745.filter (ordered (1362,0))
def p754:List Nat := p745++[1364]
def ms754:List (Nat×Nat) := ms745.filter (ordered (1364,0))
def p755:List Nat := p721++[677]
def ms755:List (Nat×Nat) := ms721.filter (ordered (677,0))
def p756:List Nat := p755++[677]
def ms756:List (Nat×Nat) := ms755.filter (ordered (677,0))
def p757:List Nat := p755++[681]
def ms757:List (Nat×Nat) := ms755.filter (ordered (681,0))
def p758:List Nat := p755++[682]
def ms758:List (Nat×Nat) := ms755.filter (ordered (682,0))
def p759:List Nat := p755++[1194]
def ms759:List (Nat×Nat) := ms755.filter (ordered (1194,0))
def p760:List Nat := p755++[1322]
def ms760:List (Nat×Nat) := ms755.filter (ordered (1322,0))
def p761:List Nat := p755++[1354]
def ms761:List (Nat×Nat) := ms755.filter (ordered (1354,0))
def p762:List Nat := p755++[1362]
def ms762:List (Nat×Nat) := ms755.filter (ordered (1362,0))
def p763:List Nat := p755++[1364]
def ms763:List (Nat×Nat) := ms755.filter (ordered (1364,0))
def p764:List Nat := p721++[681]
def ms764:List (Nat×Nat) := ms721.filter (ordered (681,0))
def p765:List Nat := p721++[682]
def ms765:List (Nat×Nat) := ms721.filter (ordered (682,0))
def p766:List Nat := p721++[1194]
def ms766:List (Nat×Nat) := ms721.filter (ordered (1194,0))
def p767:List Nat := p721++[1322]
def ms767:List (Nat×Nat) := ms721.filter (ordered (1322,0))
def p768:List Nat := p721++[1354]
def ms768:List (Nat×Nat) := ms721.filter (ordered (1354,0))
def p769:List Nat := p721++[1362]
def ms769:List (Nat×Nat) := ms721.filter (ordered (1362,0))
def p770:List Nat := p721++[1364]
def ms770:List (Nat×Nat) := ms721.filter (ordered (1364,0))
def p771:List Nat := p720++[597]
def ms771:List (Nat×Nat) := ms720.filter (ordered (597,0))
def p772:List Nat := p771++[597]
def ms772:List (Nat×Nat) := ms771.filter (ordered (597,0))
def p773:List Nat := p772++[597]
def ms773:List (Nat×Nat) := ms772.filter (ordered (597,0))
def p774:List Nat := p772++[661]
def ms774:List (Nat×Nat) := ms772.filter (ordered (661,0))
def p775:List Nat := p772++[677]
def ms775:List (Nat×Nat) := ms772.filter (ordered (677,0))
def p776:List Nat := p772++[681]
def ms776:List (Nat×Nat) := ms772.filter (ordered (681,0))
def p777:List Nat := p772++[682]
def ms777:List (Nat×Nat) := ms772.filter (ordered (682,0))
def p778:List Nat := p772++[1194]
def ms778:List (Nat×Nat) := ms772.filter (ordered (1194,0))
def p779:List Nat := p772++[1322]
def ms779:List (Nat×Nat) := ms772.filter (ordered (1322,0))
def p780:List Nat := p772++[1354]
def ms780:List (Nat×Nat) := ms772.filter (ordered (1354,0))
def p781:List Nat := p772++[1362]
def ms781:List (Nat×Nat) := ms772.filter (ordered (1362,0))
def p782:List Nat := p772++[1364]
def ms782:List (Nat×Nat) := ms772.filter (ordered (1364,0))
def p783:List Nat := p771++[661]
def ms783:List (Nat×Nat) := ms771.filter (ordered (661,0))
def p784:List Nat := p783++[661]
def ms784:List (Nat×Nat) := ms783.filter (ordered (661,0))
def p785:List Nat := p783++[677]
def ms785:List (Nat×Nat) := ms783.filter (ordered (677,0))
def p786:List Nat := p783++[681]
def ms786:List (Nat×Nat) := ms783.filter (ordered (681,0))
def p787:List Nat := p783++[682]
def ms787:List (Nat×Nat) := ms783.filter (ordered (682,0))
def p788:List Nat := p783++[1194]
def ms788:List (Nat×Nat) := ms783.filter (ordered (1194,0))
def p789:List Nat := p783++[1322]
def ms789:List (Nat×Nat) := ms783.filter (ordered (1322,0))
def p790:List Nat := p783++[1354]
def ms790:List (Nat×Nat) := ms783.filter (ordered (1354,0))
def p791:List Nat := p783++[1362]
def ms791:List (Nat×Nat) := ms783.filter (ordered (1362,0))
def p792:List Nat := p783++[1364]
def ms792:List (Nat×Nat) := ms783.filter (ordered (1364,0))
def p793:List Nat := p771++[677]
def ms793:List (Nat×Nat) := ms771.filter (ordered (677,0))
def p794:List Nat := p793++[677]
def ms794:List (Nat×Nat) := ms793.filter (ordered (677,0))
def p795:List Nat := p793++[681]
def ms795:List (Nat×Nat) := ms793.filter (ordered (681,0))
def p796:List Nat := p793++[682]
def ms796:List (Nat×Nat) := ms793.filter (ordered (682,0))
def p797:List Nat := p793++[1194]
def ms797:List (Nat×Nat) := ms793.filter (ordered (1194,0))
def p798:List Nat := p793++[1322]
def ms798:List (Nat×Nat) := ms793.filter (ordered (1322,0))
def p799:List Nat := p793++[1354]
def ms799:List (Nat×Nat) := ms793.filter (ordered (1354,0))
def p800:List Nat := p793++[1362]
def ms800:List (Nat×Nat) := ms793.filter (ordered (1362,0))
def p801:List Nat := p793++[1364]
def ms801:List (Nat×Nat) := ms793.filter (ordered (1364,0))
def p802:List Nat := p771++[681]
def ms802:List (Nat×Nat) := ms771.filter (ordered (681,0))
def p803:List Nat := p771++[682]
def ms803:List (Nat×Nat) := ms771.filter (ordered (682,0))
def p804:List Nat := p771++[1194]
def ms804:List (Nat×Nat) := ms771.filter (ordered (1194,0))
def p805:List Nat := p771++[1322]
def ms805:List (Nat×Nat) := ms771.filter (ordered (1322,0))
def p806:List Nat := p771++[1354]
def ms806:List (Nat×Nat) := ms771.filter (ordered (1354,0))
def p807:List Nat := p771++[1362]
def ms807:List (Nat×Nat) := ms771.filter (ordered (1362,0))
def p808:List Nat := p771++[1364]
def ms808:List (Nat×Nat) := ms771.filter (ordered (1364,0))
def p809:List Nat := p720++[661]
def ms809:List (Nat×Nat) := ms720.filter (ordered (661,0))
def p810:List Nat := p809++[661]
def ms810:List (Nat×Nat) := ms809.filter (ordered (661,0))
def p811:List Nat := p810++[661]
def ms811:List (Nat×Nat) := ms810.filter (ordered (661,0))
def p812:List Nat := p810++[677]
def ms812:List (Nat×Nat) := ms810.filter (ordered (677,0))
def p813:List Nat := p810++[681]
def ms813:List (Nat×Nat) := ms810.filter (ordered (681,0))
def p814:List Nat := p810++[682]
def ms814:List (Nat×Nat) := ms810.filter (ordered (682,0))
def p815:List Nat := p810++[1194]
def ms815:List (Nat×Nat) := ms810.filter (ordered (1194,0))
def p816:List Nat := p810++[1322]
def ms816:List (Nat×Nat) := ms810.filter (ordered (1322,0))
def p817:List Nat := p810++[1354]
def ms817:List (Nat×Nat) := ms810.filter (ordered (1354,0))
def p818:List Nat := p810++[1362]
def ms818:List (Nat×Nat) := ms810.filter (ordered (1362,0))
def p819:List Nat := p810++[1364]
def ms819:List (Nat×Nat) := ms810.filter (ordered (1364,0))
def p820:List Nat := p809++[677]
def ms820:List (Nat×Nat) := ms809.filter (ordered (677,0))
def p821:List Nat := p820++[677]
def ms821:List (Nat×Nat) := ms820.filter (ordered (677,0))
def p822:List Nat := p820++[681]
def ms822:List (Nat×Nat) := ms820.filter (ordered (681,0))
def p823:List Nat := p820++[682]
def ms823:List (Nat×Nat) := ms820.filter (ordered (682,0))
def p824:List Nat := p820++[1194]
def ms824:List (Nat×Nat) := ms820.filter (ordered (1194,0))
def p825:List Nat := p820++[1322]
def ms825:List (Nat×Nat) := ms820.filter (ordered (1322,0))
def p826:List Nat := p820++[1354]
def ms826:List (Nat×Nat) := ms820.filter (ordered (1354,0))
def p827:List Nat := p820++[1362]
def ms827:List (Nat×Nat) := ms820.filter (ordered (1362,0))
def p828:List Nat := p820++[1364]
def ms828:List (Nat×Nat) := ms820.filter (ordered (1364,0))
def p829:List Nat := p809++[681]
def ms829:List (Nat×Nat) := ms809.filter (ordered (681,0))
def p830:List Nat := p809++[682]
def ms830:List (Nat×Nat) := ms809.filter (ordered (682,0))
def p831:List Nat := p809++[1194]
def ms831:List (Nat×Nat) := ms809.filter (ordered (1194,0))
def p832:List Nat := p809++[1322]
def ms832:List (Nat×Nat) := ms809.filter (ordered (1322,0))
def p833:List Nat := p809++[1354]
def ms833:List (Nat×Nat) := ms809.filter (ordered (1354,0))
def p834:List Nat := p809++[1362]
def ms834:List (Nat×Nat) := ms809.filter (ordered (1362,0))
def p835:List Nat := p809++[1364]
def ms835:List (Nat×Nat) := ms809.filter (ordered (1364,0))
def p836:List Nat := p720++[677]
def ms836:List (Nat×Nat) := ms720.filter (ordered (677,0))
def p837:List Nat := p836++[677]
def ms837:List (Nat×Nat) := ms836.filter (ordered (677,0))
def p838:List Nat := p836++[681]
def ms838:List (Nat×Nat) := ms836.filter (ordered (681,0))
def p839:List Nat := p836++[682]
def ms839:List (Nat×Nat) := ms836.filter (ordered (682,0))
def p840:List Nat := p836++[1194]
def ms840:List (Nat×Nat) := ms836.filter (ordered (1194,0))
def p841:List Nat := p836++[1322]
def ms841:List (Nat×Nat) := ms836.filter (ordered (1322,0))
def p842:List Nat := p836++[1354]
def ms842:List (Nat×Nat) := ms836.filter (ordered (1354,0))
def p843:List Nat := p836++[1362]
def ms843:List (Nat×Nat) := ms836.filter (ordered (1362,0))
def p844:List Nat := p836++[1364]
def ms844:List (Nat×Nat) := ms836.filter (ordered (1364,0))
def p845:List Nat := p720++[681]
def ms845:List (Nat×Nat) := ms720.filter (ordered (681,0))
def p846:List Nat := p845++[681]
def ms846:List (Nat×Nat) := ms845.filter (ordered (681,0))
def p847:List Nat := p845++[682]
def ms847:List (Nat×Nat) := ms845.filter (ordered (682,0))
def p848:List Nat := p845++[1194]
def ms848:List (Nat×Nat) := ms845.filter (ordered (1194,0))
def p849:List Nat := p845++[1322]
def ms849:List (Nat×Nat) := ms845.filter (ordered (1322,0))
def p850:List Nat := p845++[1354]
def ms850:List (Nat×Nat) := ms845.filter (ordered (1354,0))
def p851:List Nat := p845++[1362]
def ms851:List (Nat×Nat) := ms845.filter (ordered (1362,0))
def p852:List Nat := p845++[1364]
def ms852:List (Nat×Nat) := ms845.filter (ordered (1364,0))
def p853:List Nat := p720++[682]
def ms853:List (Nat×Nat) := ms720.filter (ordered (682,0))
def p854:List Nat := p720++[1194]
def ms854:List (Nat×Nat) := ms720.filter (ordered (1194,0))
def p855:List Nat := p720++[1322]
def ms855:List (Nat×Nat) := ms720.filter (ordered (1322,0))
def p856:List Nat := p720++[1354]
def ms856:List (Nat×Nat) := ms720.filter (ordered (1354,0))
def p857:List Nat := p720++[1362]
def ms857:List (Nat×Nat) := ms720.filter (ordered (1362,0))
def p858:List Nat := p720++[1364]
def ms858:List (Nat×Nat) := ms720.filter (ordered (1364,0))
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub723 : subtreeListed 11 6 1 p723 ms723 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub724 : subtreeListed 11 6 1 p724 ms724 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub725 : subtreeListed 11 6 1 p725 ms725 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub726 : subtreeListed 11 6 1 p726 ms726 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub727 : subtreeListed 11 6 1 p727 ms727 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub728 : subtreeListed 11 6 1 p728 ms728 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub729 : subtreeListed 11 6 1 p729 ms729 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub730 : subtreeListed 11 6 1 p730 ms730 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub731 : subtreeListed 11 6 1 p731 ms731 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub732 : subtreeListed 11 6 1 p732 ms732 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub733 : subtreeListed 11 6 1 p733 ms733 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub735 : subtreeListed 11 6 1 p735 ms735 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub736 : subtreeListed 11 6 1 p736 ms736 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub737 : subtreeListed 11 6 1 p737 ms737 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub738 : subtreeListed 11 6 1 p738 ms738 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub739 : subtreeListed 11 6 1 p739 ms739 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub740 : subtreeListed 11 6 1 p740 ms740 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub741 : subtreeListed 11 6 1 p741 ms741 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub742 : subtreeListed 11 6 1 p742 ms742 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub743 : subtreeListed 11 6 1 p743 ms743 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub744 : subtreeListed 11 6 1 p744 ms744 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub746 : subtreeListed 11 6 1 p746 ms746 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub747 : subtreeListed 11 6 1 p747 ms747 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub748 : subtreeListed 11 6 1 p748 ms748 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub749 : subtreeListed 11 6 1 p749 ms749 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub750 : subtreeListed 11 6 1 p750 ms750 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub751 : subtreeListed 11 6 1 p751 ms751 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub752 : subtreeListed 11 6 1 p752 ms752 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub753 : subtreeListed 11 6 1 p753 ms753 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub754 : subtreeListed 11 6 1 p754 ms754 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub756 : subtreeListed 11 6 1 p756 ms756 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub757 : subtreeListed 11 6 1 p757 ms757 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub758 : subtreeListed 11 6 1 p758 ms758 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub759 : subtreeListed 11 6 1 p759 ms759 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub760 : subtreeListed 11 6 1 p760 ms760 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub761 : subtreeListed 11 6 1 p761 ms761 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub762 : subtreeListed 11 6 1 p762 ms762 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub763 : subtreeListed 11 6 1 p763 ms763 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub764 : subtreeListed 11 7 1 p764 ms764 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub765 : subtreeListed 11 7 1 p765 ms765 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub766 : subtreeListed 11 7 1 p766 ms766 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub767 : subtreeListed 11 7 1 p767 ms767 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub768 : subtreeListed 11 7 1 p768 ms768 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub769 : subtreeListed 11 7 1 p769 ms769 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub770 : subtreeListed 11 7 1 p770 ms770 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub773 : subtreeListed 11 6 1 p773 ms773 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub774 : subtreeListed 11 6 1 p774 ms774 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub775 : subtreeListed 11 6 1 p775 ms775 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub776 : subtreeListed 11 6 1 p776 ms776 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub777 : subtreeListed 11 6 1 p777 ms777 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub778 : subtreeListed 11 6 1 p778 ms778 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub779 : subtreeListed 11 6 1 p779 ms779 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub780 : subtreeListed 11 6 1 p780 ms780 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub781 : subtreeListed 11 6 1 p781 ms781 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub782 : subtreeListed 11 6 1 p782 ms782 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub784 : subtreeListed 11 6 1 p784 ms784 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub785 : subtreeListed 11 6 1 p785 ms785 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub786 : subtreeListed 11 6 1 p786 ms786 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub787 : subtreeListed 11 6 1 p787 ms787 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub788 : subtreeListed 11 6 1 p788 ms788 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub789 : subtreeListed 11 6 1 p789 ms789 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub790 : subtreeListed 11 6 1 p790 ms790 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub791 : subtreeListed 11 6 1 p791 ms791 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub792 : subtreeListed 11 6 1 p792 ms792 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub794 : subtreeListed 11 6 1 p794 ms794 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub795 : subtreeListed 11 6 1 p795 ms795 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub796 : subtreeListed 11 6 1 p796 ms796 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub797 : subtreeListed 11 6 1 p797 ms797 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub798 : subtreeListed 11 6 1 p798 ms798 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub799 : subtreeListed 11 6 1 p799 ms799 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub800 : subtreeListed 11 6 1 p800 ms800 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub801 : subtreeListed 11 6 1 p801 ms801 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub802 : subtreeListed 11 7 1 p802 ms802 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub803 : subtreeListed 11 7 1 p803 ms803 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub804 : subtreeListed 11 7 1 p804 ms804 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub805 : subtreeListed 11 7 1 p805 ms805 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub806 : subtreeListed 11 7 1 p806 ms806 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub807 : subtreeListed 11 7 1 p807 ms807 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub808 : subtreeListed 11 7 1 p808 ms808 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub811 : subtreeListed 11 6 1 p811 ms811 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub812 : subtreeListed 11 6 1 p812 ms812 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub813 : subtreeListed 11 6 1 p813 ms813 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub814 : subtreeListed 11 6 1 p814 ms814 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub815 : subtreeListed 11 6 1 p815 ms815 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub816 : subtreeListed 11 6 1 p816 ms816 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub817 : subtreeListed 11 6 1 p817 ms817 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub818 : subtreeListed 11 6 1 p818 ms818 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub819 : subtreeListed 11 6 1 p819 ms819 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub821 : subtreeListed 11 6 1 p821 ms821 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub822 : subtreeListed 11 6 1 p822 ms822 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub823 : subtreeListed 11 6 1 p823 ms823 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub824 : subtreeListed 11 6 1 p824 ms824 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub825 : subtreeListed 11 6 1 p825 ms825 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub826 : subtreeListed 11 6 1 p826 ms826 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub827 : subtreeListed 11 6 1 p827 ms827 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub828 : subtreeListed 11 6 1 p828 ms828 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub829 : subtreeListed 11 7 1 p829 ms829 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub830 : subtreeListed 11 7 1 p830 ms830 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub831 : subtreeListed 11 7 1 p831 ms831 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub832 : subtreeListed 11 7 1 p832 ms832 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub833 : subtreeListed 11 7 1 p833 ms833 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub834 : subtreeListed 11 7 1 p834 ms834 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub835 : subtreeListed 11 7 1 p835 ms835 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub837 : subtreeListed 11 7 1 p837 ms837 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub838 : subtreeListed 11 7 1 p838 ms838 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub839 : subtreeListed 11 7 1 p839 ms839 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub840 : subtreeListed 11 7 1 p840 ms840 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub841 : subtreeListed 11 7 1 p841 ms841 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub842 : subtreeListed 11 7 1 p842 ms842 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub843 : subtreeListed 11 7 1 p843 ms843 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub844 : subtreeListed 11 7 1 p844 ms844 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub846 : subtreeListed 11 7 1 p846 ms846 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub847 : subtreeListed 11 7 1 p847 ms847 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub848 : subtreeListed 11 7 1 p848 ms848 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub849 : subtreeListed 11 7 1 p849 ms849 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub850 : subtreeListed 11 7 1 p850 ms850 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub851 : subtreeListed 11 7 1 p851 ms851 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub852 : subtreeListed 11 7 1 p852 ms852 keyRows11 := by decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub853 : subtreeListed 11 8 1 p853 ms853 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub854 : subtreeListed 11 8 1 p854 ms854 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub855 : subtreeListed 11 8 1 p855 ms855 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub856 : subtreeListed 11 8 1 p856 ms856 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub857 : subtreeListed 11 8 1 p857 ms857 keyRows11 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem sub858 : subtreeListed 11 8 1 p858 ms858 keyRows11 := by decide
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub845 : subtreeListed 11 8 1 p845 ms845 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 8 1 p845 ms845 = [(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub846
  · exact sub847
  · exact sub848
  · exact sub849
  · exact sub850
  · exact sub851
  · exact sub852
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub836 : subtreeListed 11 8 1 p836 ms836 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 8 1 p836 ms836 = [(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub837
  · exact sub838
  · exact sub839
  · exact sub840
  · exact sub841
  · exact sub842
  · exact sub843
  · exact sub844
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub820 : subtreeListed 11 7 1 p820 ms820 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p820 ms820 = [(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub821
  · exact sub822
  · exact sub823
  · exact sub824
  · exact sub825
  · exact sub826
  · exact sub827
  · exact sub828
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub810 : subtreeListed 11 7 1 p810 ms810 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p810 ms810 = [(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub811
  · exact sub812
  · exact sub813
  · exact sub814
  · exact sub815
  · exact sub816
  · exact sub817
  · exact sub818
  · exact sub819
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub809 : subtreeListed 11 8 1 p809 ms809 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 8 1 p809 ms809 = [(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub810
  · exact sub820
  · exact sub829
  · exact sub830
  · exact sub831
  · exact sub832
  · exact sub833
  · exact sub834
  · exact sub835
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub793 : subtreeListed 11 7 1 p793 ms793 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p793 ms793 = [(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub794
  · exact sub795
  · exact sub796
  · exact sub797
  · exact sub798
  · exact sub799
  · exact sub800
  · exact sub801
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub783 : subtreeListed 11 7 1 p783 ms783 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p783 ms783 = [(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub784
  · exact sub785
  · exact sub786
  · exact sub787
  · exact sub788
  · exact sub789
  · exact sub790
  · exact sub791
  · exact sub792
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub772 : subtreeListed 11 7 1 p772 ms772 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p772 ms772 = [(597,0),(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub773
  · exact sub774
  · exact sub775
  · exact sub776
  · exact sub777
  · exact sub778
  · exact sub779
  · exact sub780
  · exact sub781
  · exact sub782
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub771 : subtreeListed 11 8 1 p771 ms771 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 8 1 p771 ms771 = [(597,0),(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub772
  · exact sub783
  · exact sub793
  · exact sub802
  · exact sub803
  · exact sub804
  · exact sub805
  · exact sub806
  · exact sub807
  · exact sub808
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub755 : subtreeListed 11 7 1 p755 ms755 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p755 ms755 = [(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub756
  · exact sub757
  · exact sub758
  · exact sub759
  · exact sub760
  · exact sub761
  · exact sub762
  · exact sub763
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub745 : subtreeListed 11 7 1 p745 ms745 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p745 ms745 = [(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub746
  · exact sub747
  · exact sub748
  · exact sub749
  · exact sub750
  · exact sub751
  · exact sub752
  · exact sub753
  · exact sub754
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub734 : subtreeListed 11 7 1 p734 ms734 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p734 ms734 = [(597,0),(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub735
  · exact sub736
  · exact sub737
  · exact sub738
  · exact sub739
  · exact sub740
  · exact sub741
  · exact sub742
  · exact sub743
  · exact sub744
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub722 : subtreeListed 11 7 1 p722 ms722 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 7 1 p722 ms722 = [(341,0),(597,0),(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub723
  · exact sub724
  · exact sub725
  · exact sub726
  · exact sub727
  · exact sub728
  · exact sub729
  · exact sub730
  · exact sub731
  · exact sub732
  · exact sub733
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub721 : subtreeListed 11 8 1 p721 ms721 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 8 1 p721 ms721 = [(341,0),(597,0),(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub722
  · exact sub734
  · exact sub745
  · exact sub755
  · exact sub764
  · exact sub765
  · exact sub766
  · exact sub767
  · exact sub768
  · exact sub769
  · exact sub770
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sub720 : subtreeListed 11 9 1 p720 ms720 keyRows11 := by
  apply subtree_step
  intro v hv
  have he : stepChoices 11 9 1 p720 ms720 = [(341,0),(597,0),(661,0),(677,0),(681,0),(682,0),(1194,0),(1322,0),(1354,0),(1362,0),(1364,0)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sub721
  · exact sub771
  · exact sub809
  · exact sub836
  · exact sub845
  · exact sub853
  · exact sub854
  · exact sub855
  · exact sub856
  · exact sub857
  · exact sub858
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem root_all11 : subtreeListed 11 9 1 [] data11 keyRows11 := sub720
end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cover11 (m:List Nat) (hm9:m.length=9)
    (hm:∀ z∈m,maskOK 11 z=true) (hs:m.Pairwise (before 11))
    (hr:∀ i<11,cnt m i=4) (hdis:distinctRows 11 m=true):∃ n,good 11 m n := by
  have hw:∀ z∈m,weight 11 z≤11/2:=by
    intro z hz
    have hh:=hm z hz
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.2
  have hsum:1=(m.map (cost 11)).sum:=(total_cost 11 m hm9 hw hr).symm
  have hdata:∀ z∈m,(z,cost 11 z)∈data11:=by
    intro z hz
    have hh:=hm z hz
    have hhh:=hh
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hhh
    have hb:cost 11 z≤1:=by
      rw [hsum]
      exact cost_mem_le_sum 11 m z hz
    rw [data_eq11,dataExpected]
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hhh.1.1,hh⟩,decide_eq_true hb⟩,rfl⟩
  have hgen:=genFast_complete 11 data11 m [] 1 hdata hs hsum
    (by simpa using hr) (by simpa using hdis)
  simp only [List.nil_append,hm9] at hgen
  have hh:=List.all_eq_true.mp root_all11 m hgen
  exact lookup_good 11 keyRows11 m keyCheck11 (of_decide_eq_true hh)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual11 (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin 11 ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i,C.Adj (x i) (x (i+1)))
    (hchord:∀ i j:Fin 11,C.Adj (x i) (x j)→(i.val+1)%11=j.val ∨ (j.val+1)%11=i.val) :
    TwoAttachment.target ⊑ Cᶜ :=
  actual_cycle 11 (by decide) C ht S hS hI hg x hx hc hedge hchord cover11

end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle

def fitB (n:Nat) (s:List (Nat×Nat)):Bool :=
  s.all fun z=>Nat.ble z.1 4 && Nat.ble 4 (z.1+n)
def openB (n:Nat) (z:Nat×Nat):Bool :=
  Nat.blt z.1 4 && Nat.blt 4 (z.1+n)
def safeB (n:Nat) (a b:Nat×Nat):Bool :=
  openB n a && openB n b || !(a.2==b.2)
def compatB (n:Nat):List (Nat×Nat)→Bool
  | []=>true
  | a::l=>l.all (safeB n a) && compatB n l
def orderB (a b:Nat×Nat):Bool :=
  Nat.blt a.2 b.2 || ((a.2==b.2) && Nat.ble a.1 b.1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem fitB_eq (n:Nat) (s:List (Nat×Nat)) : fitB n s=fastFit n s := by
  unfold fitB fastFit
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem openB_eq (n:Nat) (z:Nat×Nat) : openB n z=openState n z := by
  unfold openB openState
  apply Bool.eq_iff_iff.mpr
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem safeB_eq (n:Nat) (a b:Nat×Nat) : safeB n a b=safePair n a b := by
  unfold safeB safePair
  rw [openB_eq,openB_eq]
  apply Bool.eq_iff_iff.mpr
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem compatB_eq (n:Nat) (s:List (Nat×Nat)) : compatB n s=fastCompat n s := by
  induction s with
  | nil=>rfl
  | cons a l ih=>
    simp only [compatB,fastCompat,ih]
    rw [show safeB n a=safePair n a from funext (safeB_eq n a)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem orderB_eq (a b:Nat×Nat) : orderB a b=ordered a b := by
  unfold orderB ordered
  apply Bool.eq_iff_iff.mpr
  simp
def okB (n d:Nat) (s:List (Nat×Nat)) (z:Nat×Nat):Bool :=
  Nat.ble (z.2*n) d && fitB (n-1) (extendState s z.1) && compatB (n-1) (extendState s z.1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem okB_eq (n d:Nat) (s:List (Nat×Nat)) (z:Nat×Nat):
    okB n d s z=(decide (z.2*n≤d) && fastFit (n-1) (extendState s z.1) && fastCompat (n-1) (extendState s z.1)):=by
  unfold okB
  rw [fitB_eq,compatB_eq]
  apply Bool.eq_iff_iff.mpr
  simp

-- Direct Boolean checker never materializes the full recursively generated list.
def verifyB (k:Nat) (rows:List (List Nat)) : List (Nat×Nat)→Nat→Nat→List Nat→List (Nat×Nat)→Bool
  | _,0,d,p,s => !(d==0 && fitB 0 s && distinctRows k p) || rows.contains p
  | ms,n+1,d,p,s =>
    ms.all fun z=> !(okB (n+1) d s z) ||
      verifyB k rows (ms.filter (orderB z)) n (d-z.2) (p++[z.1]) (extendState s z.1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem verifyB_sound (k:Nat) (rows:List (List Nat)) (ms:List (Nat×Nat)) (n d:Nat) (p:List Nat) (s:List (Nat×Nat))
    (h:verifyB k rows ms n d p s=true) (l:List Nat) (hl:l∈genFast k ms n d p s):l∈rows := by
  induction n generalizing d p s ms with
  | zero=>
    by_cases hc:d=0 && fastFit 0 s && distinctRows k p
    · simp [genFast,hc] at hl
      subst l
      have hc' : (d==0 && fitB 0 s && distinctRows k p)=true := by simpa [fitB_eq] using hc
      rw [verifyB,hc',Bool.not_true,Bool.false_or] at h
      simpa using h
    · simp [genFast,hc] at hl
  | succ n ih=>
    simp only [genFast,List.mem_flatMap,List.mem_filter] at hl
    obtain ⟨z,⟨hz,hz'⟩,hl⟩:=hl
    have hh:=List.all_eq_true.mp h z hz
    change (!(okB (n+1) d s z) || _)=true at hh
    have he:okB (n+1) d s z=true:=by simpa [okB_eq] using hz'
    rw [he] at hh
    simp only [Bool.not_true,Bool.false_or] at hh
    have eqf:orderB z=ordered z:=funext (orderB_eq z)
    rw [eqf] at hh
    exact ih _ _ _ _ hh hl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem subtree_of_verify (k n d:Nat) (p:List Nat) (ms:List (Nat×Nat)) (rr:List (List Nat×Nat))
    (h:verifyB k (rr.map Prod.fst) ms n d p (rowState k p)=true):
    subtreeListed k n d p ms rr:=by
  unfold subtreeListed
  apply List.all_eq_true.mpr
  intro l hl
  exact decide_eq_true (verifyB_sound k _ _ _ _ _ _ h _ hl)
end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle

def smallEdge (t:Nat) (d:List Nat) (i j:Fin (t+12)):Bool :=
  if i=j then false else
  let a:=(min i j).val
  let b:=(max i j).val
  if b<t then false
  else if a<t then d[a]!.testBit (b-t)
  else b-a==1 || b-a==11

def smallDecode (t n:Nat) (i:Fin 11):Fin (t+12):=
  ⟨(n/16^i.val%16)%(t+12),Nat.mod_lt _ (by omega)⟩

def smallGood (t:Nat) (d:List Nat) (n:Nat):Prop :=
  Function.Injective (smallDecode t n) ∧
  ∀ i j:Fin 11,smallEdge t d (smallDecode t n i) (smallDecode t n j)=true→FiveCore.mask i j=true
instance (t:Nat) (d:List Nat) (n:Nat):Decidable (smallGood t d n):=by unfold smallGood;infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem projection_good (t:Nat) (d m:List Nat) (n:Nat)
    (hd:smallGood t d n) (f:Fin t ↪ Fin 9)
    (hf:∀ i:Fin t,d[i.val]! = m[(f i).val]!) :
    ∃ q:Fin 11→Fin 21,Function.Injective q ∧ ∀ i j:Fin 11,edge 12 m (q i) (q j)=true→FiveCore.mask i j=true := by
  -- Encode the 11 chosen destination vertices in radix32, using the standard encoding theorem below.
  let g:Fin (t+12)→Fin (9+12):=Fin.addCases (m:=t) (n:=12)
    (motive:=fun _=>Fin (9+12)) (fun i=>Fin.castAdd 12 (f i)) (fun j=>Fin.natAdd 9 j)
  have hL (i:Fin t):g (Fin.castAdd 12 i)=Fin.castAdd 12 (f i):=Fin.addCases_left _
  have hR (i:Fin 12):g (Fin.natAdd t i)=Fin.natAdd 9 i:=Fin.addCases_right _
  have hg:Function.Injective g:=by
    intro i j
    refine Fin.addCases (motive:=fun i=>g i=g j→i=j) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>g (Fin.castAdd 12 a)=g j→Fin.castAdd 12 a=j) ?_ ?_ j
      · intro b h;rw [hL,hL] at h
        exact congrArg (Fin.castAdd 12) (f.injective (Fin.castAdd_injective 9 12 h))
      · intro b h;rw [hL,hR] at h
        have hh:=congrArg Fin.val h
        change (f a).val=9+b.val at hh;omega
    · intro a
      refine Fin.addCases (motive:=fun j=>g (Fin.natAdd t a)=g j→Fin.natAdd t a=j) ?_ ?_ j
      · intro b h;rw [hR,hL] at h
        have hh:=congrArg Fin.val h
        change 9+a.val=(f b).val at hh;omega
      · intro b h;rw [hR,hR] at h
        have hh:=congrArg Fin.val h
        change 9+a.val=9+b.val at hh
        exact congrArg (Fin.natAdd t) (Fin.ext (by omega))
  have hsym (i j:Fin (t+12)):smallEdge t d i j=smallEdge t d j i:=by
    unfold smallEdge;rw [min_comm,max_comm];by_cases h:i=j <;> simp [h,Ne.symm]
  have hsym' (i j:Fin (9+12)):edge 12 m i j=edge 12 m j i:=by
    unfold edge;rw [min_comm,max_comm];by_cases h:i=j <;> simp [h,Ne.symm]
  have he (i j:Fin (t+12)):edge 12 m (g i) (g j)=smallEdge t d i j:=by
    refine Fin.addCases (motive:=fun i=>edge 12 m (g i) (g j)=smallEdge t d i j) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>edge 12 m (g (Fin.castAdd 12 a)) (g j)=smallEdge t d (Fin.castAdd 12 a) j) ?_ ?_ j
      · intro b;rw [hL,hL]
        unfold edge smallEdge
        have ha:(max (Fin.castAdd 12 (f a)) (Fin.castAdd 12 (f b))).val<9:=by
          rcases le_total (f a) (f b) with h|h
          · rw [max_eq_right (show Fin.castAdd 12 (f a)≤Fin.castAdd 12 (f b) from h)];exact (f b).isLt
          · rw [max_eq_left (show Fin.castAdd 12 (f b)≤Fin.castAdd 12 (f a) from h)];exact (f a).isLt
        have hb:(max (Fin.castAdd 12 a) (Fin.castAdd 12 b)).val<t:=by
          rcases le_total a b with h|h
          · rw [max_eq_right (show Fin.castAdd 12 a≤Fin.castAdd 12 b from h)];exact b.isLt
          · rw [max_eq_left (show Fin.castAdd 12 b≤Fin.castAdd 12 a from h)];exact a.isLt
        simp [ha,hb]
      · intro b;rw [hL,hR]
        have hlt:Fin.castAdd 12 a<Fin.natAdd t b:=by change a.val<t+b.val;omega
        have hlt':Fin.castAdd 12 (f a)<Fin.natAdd 9 b:=by change (f a).val<9+b.val;omega
        unfold edge smallEdge
        rw [if_neg hlt.ne,if_neg hlt'.ne,min_eq_left hlt.le,max_eq_right hlt.le,min_eq_left hlt'.le,max_eq_right hlt'.le]
        simp only [Fin.val_natAdd,Fin.val_castAdd]
        have h1:¬9+b.val<9:=by omega
        have h2:¬t+b.val<t:=by omega
        rw [if_neg h1,if_pos (f a).isLt,if_neg h2,if_pos a.isLt]
        simp only [Nat.add_sub_cancel_left,hf]
    · intro a
      refine Fin.addCases (motive:=fun j=>edge 12 m (g (Fin.natAdd t a)) (g j)=smallEdge t d (Fin.natAdd t a) j) ?_ ?_ j
      · intro b;rw [hsym',hsym]
        rw [hR,hL]
        have hlt:Fin.castAdd 12 b<Fin.natAdd t a:=by change b.val<t+a.val;omega
        have hlt':Fin.castAdd 12 (f b)<Fin.natAdd 9 a:=by change (f b).val<9+a.val;omega
        unfold edge smallEdge
        rw [if_neg hlt.ne,if_neg hlt'.ne,min_eq_left hlt.le,max_eq_right hlt.le,min_eq_left hlt'.le,max_eq_right hlt'.le]
        simp only [Fin.val_natAdd,Fin.val_castAdd]
        have h1:¬9+a.val<9:=by omega
        have h2:¬t+a.val<t:=by omega
        rw [if_neg h1,if_pos (f b).isLt,if_neg h2,if_pos b.isLt]
        simp only [Nat.add_sub_cancel_left,hf]
      · intro b;rw [hR,hR]
        by_cases h:a=b
        · subst b;simp [edge,smallEdge]
        · have hn:Fin.natAdd t a≠Fin.natAdd t b:=by intro h';apply h;apply Fin.ext;have hh:=congrArg Fin.val h';change t+a.val=t+b.val at hh;omega
          have hn':Fin.natAdd 9 a≠Fin.natAdd 9 b:=by intro h';apply h;apply Fin.ext;have hh:=congrArg Fin.val h';change 9+a.val=9+b.val at hh;omega
          unfold edge smallEdge
          rw [if_neg hn',if_neg hn]
          rcases le_total a b with hab|hab
          · have h1:Fin.natAdd 9 a≤Fin.natAdd 9 b:=by change 9+a.val≤9+b.val;omega
            have h2:Fin.natAdd t a≤Fin.natAdd t b:=by change t+a.val≤t+b.val;omega
            rw [min_eq_left h1,max_eq_right h1,min_eq_left h2,max_eq_right h2]
            simp only [Fin.val_natAdd]
            simp [show ¬9+a.val<9 by omega,show ¬9+b.val<9 by omega,show ¬t+a.val<t by omega,show ¬t+b.val<t by omega]
            rw [show 9+b.val-(9+a.val)=b.val-a.val by omega,show t+b.val-(t+a.val)=b.val-a.val by omega]
          · have h1:Fin.natAdd 9 b≤Fin.natAdd 9 a:=by change 9+b.val≤9+a.val;omega
            have h2:Fin.natAdd t b≤Fin.natAdd t a:=by change t+b.val≤t+a.val;omega
            rw [min_eq_right h1,max_eq_left h1,min_eq_right h2,max_eq_left h2]
            simp only [Fin.val_natAdd]
            simp [show ¬9+a.val<9 by omega,show ¬9+b.val<9 by omega,show ¬t+a.val<t by omega,show ¬t+b.val<t by omega]
            rw [show 9+a.val-(9+b.val)=a.val-b.val by omega,show t+a.val-(t+b.val)=a.val-b.val by omega]
  let z:Fin 11→Fin 21:=g ∘ smallDecode t n
  refine ⟨z,hg.comp hd.1,?_⟩
  intro i j h
  exact hd.2 i j (by simpa only [z,Function.comp_apply,he] using h)
end BEightCycle
open Finset
namespace BEightCycle
def one12 : List (Nat×Nat) := [(1194, 3421389219207), (2388, 4542661949080), (681, 5715461703593), (1362, 6888072714426), (2724, 8057663826379), (1353, 9230476163612), (2706, 10403288501025), (1317, 11576100789298), (2634, 12748913123651), (1173, 13921725461076), (2346, 1900398265189), (597, 3073210602614)]
def two12 : List ((Nat×Nat)×Nat) := [((661, 1189), 9741433594693), ((1322, 2378), 10089343775830), ((661, 2644), 11210079700327), ((1193, 1322), 12382879389304), ((2386, 2644), 13555221964681), ((677, 1193), 14727765866650), ((1354, 2386), 2706170235307), ((677, 2708), 3878445767356), ((1321, 1354), 5051257990093), ((2642, 2708), 6223801892050), ((1189, 1321), 7396345793827), ((2378, 2642), 8568889692724), ((1321, 2378), 6885321247657), ((661, 2642), 8057395453114), ((1189, 1322), 9230207725003), ((2378, 2644), 10402751623900), ((661, 1193), 11575295525677), ((1322, 2386), 12747839427634), ((677, 2644), 13920114910531), ((1193, 1354), 15092927182420), ((2386, 2708), 3071331551077), ((677, 1321), 4243875453046), ((1354, 2642), 4591785634183), ((1189, 2708), 5712521558680)]
def gate12 (p:List Nat):Bool :=
  one12.any (fun z=>p.contains z.1) || two12.any (fun z=>p.contains z.1.1 && p.contains z.1.2)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem gate12_mono (a b:List Nat) (h:∀ u∈a,u∈b) (ha:gate12 a=true):gate12 b=true := by
  simp only [gate12,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.and_eq_true] at *
  rcases ha with ⟨z,hz,hu⟩|⟨z,hz,hu,hv⟩
  · exact Or.inl ⟨z,hz,h _ hu⟩
  · exact Or.inr ⟨z,hz,h _ hu,h _ hv⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem one12_cert : one12.all (fun z=>decide (smallGood 1 [z.1] z.2))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem one12_checked (z:Nat×Nat) (h:z∈one12):smallGood 1 [z.1] z.2 :=
  of_decide_eq_true (List.all_eq_true.mp one12_cert z h)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem two12_cert : two12.all (fun z=>decide (z.1.1≠z.1.2 ∧ smallGood 2 [z.1.1,z.1.2] z.2))=true := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem two12_checked (z:(Nat×Nat)×Nat) (h:z∈two12):z.1.1≠z.1.2 ∧ smallGood 2 [z.1.1,z.1.2] z.2 :=
  of_decide_eq_true (List.all_eq_true.mp two12_cert z h)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem gate12_good (m:List Nat) (hm:m.length=9) (h:gate12 m=true):
    ∃ q:Fin 11→Fin 21,Function.Injective q ∧ ∀ i j:Fin 11,edge 12 m (q i) (q j)=true→FiveCore.mask i j=true := by
  simp only [gate12,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.and_eq_true] at h
  rcases h with ⟨z,hz,hu⟩|⟨z,hz,hu,hv⟩
  · obtain ⟨i,hi⟩:=List.mem_iff_get.mp hu
    let o:Fin 9:=⟨i.val,by simpa only [hm] using i.isLt⟩
    let f:Fin 1 ↪ Fin 9:=⟨fun _=>o,fun _ _ _=>Subsingleton.elim _ _⟩
    apply projection_good 1 [z.1] m z.2 (one12_checked z hz) f
    intro j
    fin_cases j
    change z.1=m[i.val]!
    rw [getElem!_pos m i.val i.isLt]
    exact hi.symm
  · obtain ⟨hneq,hgood⟩:=two12_checked z hz
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hu
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hv
    let a:Fin 9:=⟨i.val,by simpa only [hm] using i.isLt⟩
    let b:Fin 9:=⟨j.val,by simpa only [hm] using j.isLt⟩
    have hn:a≠b:=by
      intro h
      have he:i=j:=Fin.ext (show i.val=j.val from congrArg (fun x:Fin 9=>x.val) h)
      exact hneq (hi.symm.trans (he ▸ hj))
    let f:Fin 2 ↪ Fin 9:=⟨![a,b],by intro u v h;fin_cases u <;> fin_cases v <;> simp_all [Matrix.cons_val_zero,Matrix.cons_val_one]⟩
    apply projection_good 2 [z.1.1,z.1.2] m z.2 hgood f
    intro q
    fin_cases q
    · change z.1.1=m[i.val]!
      rw [getElem!_pos m i.val i.isLt];exact hi.symm
    · change z.1.2=m[j.val]!
      rw [getElem!_pos m j.val j.isLt];exact hj.symm
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def oneBlock (a:Nat):Bool:=one12.any (fun z=>z.1==a)
def pairBlock (a b:Nat):Bool:=two12.any (fun z=>(z.1.1==a && z.1.2==b)||(z.1.1==b && z.1.2==a))
def removeSingles (ms:List (Nat×Nat)):List (Nat×Nat):=ms.filter (fun z=>!(oneBlock z.1))
def removePairs (a:Nat) (ms:List (Nat×Nat)):List (Nat×Nat):=ms.filter (fun z=>!(pairBlock a z.1))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem one_false (p:List Nat) (a:Nat) (ha:a∈p) (h:gate12 p=false):oneBlock a=false:=by
  apply Bool.eq_false_iff.mpr
  intro hg
  have hp:gate12 p=true:=by
    simp only [oneBlock,List.any_eq_true,beq_iff_eq] at hg
    obtain ⟨z,hz,he⟩:=hg
    rw [gate12,Bool.or_eq_true]
    exact Or.inl (List.any_eq_true.mpr ⟨z,hz,List.contains_iff_mem.mpr (he.symm ▸ ha)⟩)
  rw [h] at hp;contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem pair_false (p:List Nat) (a b:Nat) (ha:a∈p) (hb:b∈p) (h:gate12 p=false):pairBlock a b=false:=by
  apply Bool.eq_false_iff.mpr
  intro hg
  simp only [pairBlock,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hg
  obtain ⟨z,hz,he⟩:=hg
  have hp:gate12 p=true:=by
    rw [gate12,Bool.or_eq_true]
    right;apply List.any_eq_true.mpr
    refine ⟨z,hz,?_⟩
    simp only [Bool.and_eq_true,List.contains_iff_mem]
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨h1.symm ▸ ha,h2.symm ▸ hb⟩
    · exact ⟨h1.symm ▸ hb,h2.symm ▸ ha⟩
  rw [h] at hp;contradiction
def genPAvoid : List (Nat×Nat)→Nat→Nat→List Nat→List (Nat×Nat)→List (List Nat)
  | _,0,d,p,s=>if d=0 && fastFit 0 s && distinctRows 12 p then [p] else []
  | ms,n+1,d,p,s=>
    (ms.filter (fun z=>decide (z.2*(n+1)≤d) && fastFit n (extendState s z.1) && fastCompat n (extendState s z.1))).flatMap
      fun z=>genPAvoid (removePairs z.1 (ms.filter (ordered z))) n (d-z.2) (p++[z.1]) (extendState s z.1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem genPAvoid_complete (ms:List (Nat×Nat)) (l p:List Nat) (d:Nat)
    (hm:∀ a∈l,(a,cost 12 a)∈ms)
    (hs:l.Pairwise (before 12)) (hd:d=(l.map (cost 12)).sum)
    (hrow:∀ i<12,cnt (p++l) i=4)
    (hdis:distinctRows 12 (p++l)=true) (hng:gate12 (p++l)=false):
    p++l∈genPAvoid ms l.length d p (rowState 12 p) := by
  induction l generalizing p d ms with
  | nil=>
    have hd':d=0:=by simpa using hd
    have hf:=fastFit_completion 12 p [] hrow
    change fastFit 0 (rowState 12 p)=true at hf
    simpa [genPAvoid,hd',hf] using (show distinctRows 12 p=true by simpa using hdis)
  | cons a l ih=>
    have hma:=hm a (by simp)
    have hsort:=List.pairwise_cons.mp hs
    have hd':d=cost 12 a+(l.map (cost 12)).sum:=by simpa using hd
    have hcost:cost 12 a*(l.length+1)≤d:=by
      have hh:=sum_lower l 12 a (fun b hb=>before_cost 12 a b (hsort.1 b hb))
      rw [Nat.mul_succ];omega
    have hrows:∀ i<12,cnt ((p++[a])++l) i=4:=by simpa only [List.append_assoc,List.singleton_append] using hrow
    have hdist:distinctRows 12 ((p++[a])++l)=true:=by simpa only [List.append_assoc,List.singleton_append] using hdis
    have hf:=fastFit_completion 12 (p++[a]) l hrows
    have hc:=fastCompat_completion 12 (p++[a]) l hrows hdist
    have hh:(p++[a])++l∈genPAvoid (removePairs a (ms.filter (ordered (a,cost 12 a)))) l.length
        (d-cost 12 a) (p++[a]) (rowState 12 (p++[a])) := by
      apply ih
      · intro b hb
        apply List.mem_filter.mpr
        refine ⟨List.mem_filter.mpr ⟨hm b (by simp [hb]),?_⟩,?_⟩
        · exact ordered_cost 12 a b (hsort.1 b hb)
        · have he:=pair_false (p++a::l) a b (by simp) (by simp [hb]) hng
          change (!(pairBlock a b))=true
          rw [he];rfl
      · exact hsort.2
      · omega
      · exact hrows
      · exact hdist
      · simpa only [List.append_assoc,List.singleton_append] using hng
    simp only [List.length_cons,genPAvoid,List.mem_flatMap,List.mem_filter]
    refine ⟨(a,cost 12 a),⟨hma,?_⟩,?_⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq]
      rw [extend_eq]
      exact ⟨⟨hcost,hf⟩,hc⟩
    · rw [extend_eq]
      simpa only [List.append_assoc,List.singleton_append] using hh

def emptyPAvoid (ms:List (Nat×Nat)) (n:Nat) : Nat→List Nat→List (Nat×Nat)→Bool :=
  match n with
  | 0=>fun d p s=> !(d==0 && fitB 0 s && distinctRows 12 p)
  | n+1=>fun d p s=>ms.all fun z=>
      !(okB (n+1) d s z) ||
      emptyPAvoid (removePairs z.1 (ms.filter (orderB z))) n (d-z.2) (p++[z.1]) (extendState s z.1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem emptyPAvoid_sound (ms:List (Nat×Nat)) (n d:Nat) (p:List Nat) (s:List (Nat×Nat))
    (h:emptyPAvoid ms n d p s=true) (l:List Nat) (hl:l∈genPAvoid ms n d p s):False := by
  induction n generalizing d p s ms with
  | zero=>
    by_cases hc:d=0 && fastFit 0 s && distinctRows 12 p
    · have hc' : (d==0 && fitB 0 s && distinctRows 12 p)=true:=by simpa [fitB_eq] using hc
      simp [emptyPAvoid,hc'] at h
    · simp [genPAvoid,hc] at hl
  | succ n ih=>
    simp only [genPAvoid,List.mem_flatMap,List.mem_filter] at hl
    obtain ⟨z,⟨hz,hz'⟩,hl⟩:=hl
    have hh:=List.all_eq_true.mp h z hz
    have he:okB (n+1) d s z=true:=by simpa [okB_eq] using hz'
    change (!(okB (n+1) d s z) || _)=true at hh
    simp only [he,Bool.not_true,Bool.false_or] at hh
    rw [show orderB z=ordered z from funext (orderB_eq z)] at hh
    exact ih _ _ _ _ hh hl

def pavoidSubtree (n d:Nat) (p:List Nat) (ms:List (Nat×Nat)):Prop :=
  ∀ l∈genPAvoid ms n d p (rowState 12 p),False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem pavoid_of_check (n d:Nat) (p:List Nat) (ms:List (Nat×Nat))
    (h:emptyPAvoid ms n d p (rowState 12 p)=true):pavoidSubtree n d p ms:=
  fun l hl=>emptyPAvoid_sound ms n d p _ h l hl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem pavoid_step (n d:Nat) (p:List Nat) (ms:List (Nat×Nat))
    (h:∀ z∈stepChoices 12 (n+1) d p ms,
      pavoidSubtree n (d-z.2) (p++[z.1]) (removePairs z.1 (ms.filter (ordered z)))):
    pavoidSubtree (n+1) d p ms:=by
  intro l hl
  simp only [genPAvoid,List.mem_flatMap,List.mem_filter] at hl
  obtain ⟨z,hz,hl⟩:=hl
  have hz':z∈stepChoices 12 (n+1) d p ms:=by simpa only [stepChoices,Nat.add_sub_cancel,List.mem_filter] using hz
  have hh:=h z hz'
  rw [extend_eq] at hl
  exact hh l hl
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
def gp0:List Nat:=preCols 12 0 3
def gm0:List (Nat×Nat):=removeSingles (lowData data12 1)
def gp1:List Nat:=gp0++[341]
def gm1:List (Nat×Nat):=removePairs 341 (gm0.filter (ordered (341,1)))
def gp2:List Nat:=gp0++[1109]
def gm2:List (Nat×Nat):=removePairs 1109 (gm0.filter (ordered (1109,1)))
def gp3:List Nat:=gp0++[1301]
def gm3:List (Nat×Nat):=removePairs 1301 (gm0.filter (ordered (1301,1)))
def gp4:List Nat:=gp0++[1349]
def gm4:List (Nat×Nat):=removePairs 1349 (gm0.filter (ordered (1349,1)))
def gp5:List Nat:=gp0++[1361]
def gm5:List (Nat×Nat):=removePairs 1361 (gm0.filter (ordered (1361,1)))
def gp6:List Nat:=gp0++[1364]
def gm6:List (Nat×Nat):=removePairs 1364 (gm0.filter (ordered (1364,1)))
def gp7:List Nat:=preCols 12 1 2
def gm7:List (Nat×Nat):=removeSingles (lowData data12 1)
def gp8:List Nat:=gp7++[341]
def gm8:List (Nat×Nat):=removePairs 341 (gm7.filter (ordered (341,1)))
def gp9:List Nat:=gp8++[341]
def gm9:List (Nat×Nat):=removePairs 341 (gm8.filter (ordered (341,1)))
def gp10:List Nat:=gp8++[661]
def gm10:List (Nat×Nat):=removePairs 661 (gm8.filter (ordered (661,1)))
def gp11:List Nat:=gp8++[677]
def gm11:List (Nat×Nat):=removePairs 677 (gm8.filter (ordered (677,1)))
def gp12:List Nat:=gp8++[682]
def gm12:List (Nat×Nat):=removePairs 682 (gm8.filter (ordered (682,1)))
def gp13:List Nat:=gp8++[1109]
def gm13:List (Nat×Nat):=removePairs 1109 (gm8.filter (ordered (1109,1)))
def gp14:List Nat:=gp8++[1189]
def gm14:List (Nat×Nat):=removePairs 1189 (gm8.filter (ordered (1189,1)))
def gp15:List Nat:=gp8++[1193]
def gm15:List (Nat×Nat):=removePairs 1193 (gm8.filter (ordered (1193,1)))
def gp16:List Nat:=gp8++[1301]
def gm16:List (Nat×Nat):=removePairs 1301 (gm8.filter (ordered (1301,1)))
def gp17:List Nat:=gp8++[1321]
def gm17:List (Nat×Nat):=removePairs 1321 (gm8.filter (ordered (1321,1)))
def gp18:List Nat:=gp8++[1322]
def gm18:List (Nat×Nat):=removePairs 1322 (gm8.filter (ordered (1322,1)))
def gp19:List Nat:=gp8++[1349]
def gm19:List (Nat×Nat):=removePairs 1349 (gm8.filter (ordered (1349,1)))
def gp20:List Nat:=gp8++[1354]
def gm20:List (Nat×Nat):=removePairs 1354 (gm8.filter (ordered (1354,1)))
def gp21:List Nat:=gp8++[1361]
def gm21:List (Nat×Nat):=removePairs 1361 (gm8.filter (ordered (1361,1)))
def gp22:List Nat:=gp8++[1364]
def gm22:List (Nat×Nat):=removePairs 1364 (gm8.filter (ordered (1364,1)))
def gp23:List Nat:=gp8++[2218]
def gm23:List (Nat×Nat):=removePairs 2218 (gm8.filter (ordered (2218,1)))
def gp24:List Nat:=gp8++[2378]
def gm24:List (Nat×Nat):=removePairs 2378 (gm8.filter (ordered (2378,1)))
def gp25:List Nat:=gp8++[2386]
def gm25:List (Nat×Nat):=removePairs 2386 (gm8.filter (ordered (2386,1)))
def gp26:List Nat:=gp8++[2602]
def gm26:List (Nat×Nat):=removePairs 2602 (gm8.filter (ordered (2602,1)))
def gp27:List Nat:=gp8++[2642]
def gm27:List (Nat×Nat):=removePairs 2642 (gm8.filter (ordered (2642,1)))
def gp28:List Nat:=gp8++[2644]
def gm28:List (Nat×Nat):=removePairs 2644 (gm8.filter (ordered (2644,1)))
def gp29:List Nat:=gp8++[2698]
def gm29:List (Nat×Nat):=removePairs 2698 (gm8.filter (ordered (2698,1)))
def gp30:List Nat:=gp8++[2708]
def gm30:List (Nat×Nat):=removePairs 2708 (gm8.filter (ordered (2708,1)))
def gp31:List Nat:=gp8++[2722]
def gm31:List (Nat×Nat):=removePairs 2722 (gm8.filter (ordered (2722,1)))
def gp32:List Nat:=gp8++[2728]
def gm32:List (Nat×Nat):=removePairs 2728 (gm8.filter (ordered (2728,1)))
def gp33:List Nat:=gp7++[661]
def gm33:List (Nat×Nat):=removePairs 661 (gm7.filter (ordered (661,1)))
def gp34:List Nat:=gp33++[1109]
def gm34:List (Nat×Nat):=removePairs 1109 (gm33.filter (ordered (1109,1)))
def gp35:List Nat:=gp33++[1301]
def gm35:List (Nat×Nat):=removePairs 1301 (gm33.filter (ordered (1301,1)))
def gp36:List Nat:=gp33++[1321]
def gm36:List (Nat×Nat):=removePairs 1321 (gm33.filter (ordered (1321,1)))
def gp37:List Nat:=gp33++[1322]
def gm37:List (Nat×Nat):=removePairs 1322 (gm33.filter (ordered (1322,1)))
def gp38:List Nat:=gp33++[1349]
def gm38:List (Nat×Nat):=removePairs 1349 (gm33.filter (ordered (1349,1)))
def gp39:List Nat:=gp33++[1354]
def gm39:List (Nat×Nat):=removePairs 1354 (gm33.filter (ordered (1354,1)))
def gp40:List Nat:=gp33++[1361]
def gm40:List (Nat×Nat):=removePairs 1361 (gm33.filter (ordered (1361,1)))
def gp41:List Nat:=gp33++[1364]
def gm41:List (Nat×Nat):=removePairs 1364 (gm33.filter (ordered (1364,1)))
def gp42:List Nat:=gp33++[2218]
def gm42:List (Nat×Nat):=removePairs 2218 (gm33.filter (ordered (2218,1)))
def gp43:List Nat:=gp33++[2378]
def gm43:List (Nat×Nat):=removePairs 2378 (gm33.filter (ordered (2378,1)))
def gp44:List Nat:=gp33++[2386]
def gm44:List (Nat×Nat):=removePairs 2386 (gm33.filter (ordered (2386,1)))
def gp45:List Nat:=gp33++[2602]
def gm45:List (Nat×Nat):=removePairs 2602 (gm33.filter (ordered (2602,1)))
def gp46:List Nat:=gp7++[677]
def gm46:List (Nat×Nat):=removePairs 677 (gm7.filter (ordered (677,1)))
def gp47:List Nat:=gp46++[1109]
def gm47:List (Nat×Nat):=removePairs 1109 (gm46.filter (ordered (1109,1)))
def gp48:List Nat:=gp46++[1301]
def gm48:List (Nat×Nat):=removePairs 1301 (gm46.filter (ordered (1301,1)))
def gp49:List Nat:=gp46++[1322]
def gm49:List (Nat×Nat):=removePairs 1322 (gm46.filter (ordered (1322,1)))
def gp50:List Nat:=gp46++[1349]
def gm50:List (Nat×Nat):=removePairs 1349 (gm46.filter (ordered (1349,1)))
def gp51:List Nat:=gp46++[1354]
def gm51:List (Nat×Nat):=removePairs 1354 (gm46.filter (ordered (1354,1)))
def gp52:List Nat:=gp46++[1361]
def gm52:List (Nat×Nat):=removePairs 1361 (gm46.filter (ordered (1361,1)))
def gp53:List Nat:=gp46++[1364]
def gm53:List (Nat×Nat):=removePairs 1364 (gm46.filter (ordered (1364,1)))
def gp54:List Nat:=gp46++[2378]
def gm54:List (Nat×Nat):=removePairs 2378 (gm46.filter (ordered (2378,1)))
def gp55:List Nat:=gp46++[2386]
def gm55:List (Nat×Nat):=removePairs 2386 (gm46.filter (ordered (2386,1)))
def gp56:List Nat:=gp46++[2642]
def gm56:List (Nat×Nat):=removePairs 2642 (gm46.filter (ordered (2642,1)))
def gp57:List Nat:=gp7++[682]
def gm57:List (Nat×Nat):=removePairs 682 (gm7.filter (ordered (682,1)))
def gp58:List Nat:=gp7++[1109]
def gm58:List (Nat×Nat):=removePairs 1109 (gm7.filter (ordered (1109,1)))
def gp59:List Nat:=gp58++[1109]
def gm59:List (Nat×Nat):=removePairs 1109 (gm58.filter (ordered (1109,1)))
def gp60:List Nat:=gp58++[1189]
def gm60:List (Nat×Nat):=removePairs 1189 (gm58.filter (ordered (1189,1)))
def gp61:List Nat:=gp58++[1193]
def gm61:List (Nat×Nat):=removePairs 1193 (gm58.filter (ordered (1193,1)))
def gp62:List Nat:=gp58++[1301]
def gm62:List (Nat×Nat):=removePairs 1301 (gm58.filter (ordered (1301,1)))
def gp63:List Nat:=gp58++[1321]
def gm63:List (Nat×Nat):=removePairs 1321 (gm58.filter (ordered (1321,1)))
def gp64:List Nat:=gp58++[1322]
def gm64:List (Nat×Nat):=removePairs 1322 (gm58.filter (ordered (1322,1)))
def gp65:List Nat:=gp58++[1349]
def gm65:List (Nat×Nat):=removePairs 1349 (gm58.filter (ordered (1349,1)))
def gp66:List Nat:=gp58++[1354]
def gm66:List (Nat×Nat):=removePairs 1354 (gm58.filter (ordered (1354,1)))
def gp67:List Nat:=gp58++[1361]
def gm67:List (Nat×Nat):=removePairs 1361 (gm58.filter (ordered (1361,1)))
def gp68:List Nat:=gp58++[1364]
def gm68:List (Nat×Nat):=removePairs 1364 (gm58.filter (ordered (1364,1)))
def gp69:List Nat:=gp58++[2218]
def gm69:List (Nat×Nat):=removePairs 2218 (gm58.filter (ordered (2218,1)))
def gp70:List Nat:=gp58++[2378]
def gm70:List (Nat×Nat):=removePairs 2378 (gm58.filter (ordered (2378,1)))
def gp71:List Nat:=gp58++[2386]
def gm71:List (Nat×Nat):=removePairs 2386 (gm58.filter (ordered (2386,1)))
def gp72:List Nat:=gp58++[2602]
def gm72:List (Nat×Nat):=removePairs 2602 (gm58.filter (ordered (2602,1)))
def gp73:List Nat:=gp58++[2642]
def gm73:List (Nat×Nat):=removePairs 2642 (gm58.filter (ordered (2642,1)))
def gp74:List Nat:=gp58++[2644]
def gm74:List (Nat×Nat):=removePairs 2644 (gm58.filter (ordered (2644,1)))
def gp75:List Nat:=gp58++[2698]
def gm75:List (Nat×Nat):=removePairs 2698 (gm58.filter (ordered (2698,1)))
def gp76:List Nat:=gp58++[2708]
def gm76:List (Nat×Nat):=removePairs 2708 (gm58.filter (ordered (2708,1)))
def gp77:List Nat:=gp58++[2722]
def gm77:List (Nat×Nat):=removePairs 2722 (gm58.filter (ordered (2722,1)))
def gp78:List Nat:=gp58++[2728]
def gm78:List (Nat×Nat):=removePairs 2728 (gm58.filter (ordered (2728,1)))
def gp79:List Nat:=gp7++[1189]
def gm79:List (Nat×Nat):=removePairs 1189 (gm7.filter (ordered (1189,1)))
def gp80:List Nat:=gp7++[1193]
def gm80:List (Nat×Nat):=removePairs 1193 (gm7.filter (ordered (1193,1)))
def gp81:List Nat:=gp7++[1301]
def gm81:List (Nat×Nat):=removePairs 1301 (gm7.filter (ordered (1301,1)))
def gp82:List Nat:=gp81++[1301]
def gm82:List (Nat×Nat):=removePairs 1301 (gm81.filter (ordered (1301,1)))
def gp83:List Nat:=gp81++[1321]
def gm83:List (Nat×Nat):=removePairs 1321 (gm81.filter (ordered (1321,1)))
def gp84:List Nat:=gp81++[1322]
def gm84:List (Nat×Nat):=removePairs 1322 (gm81.filter (ordered (1322,1)))
def gp85:List Nat:=gp81++[1349]
def gm85:List (Nat×Nat):=removePairs 1349 (gm81.filter (ordered (1349,1)))
def gp86:List Nat:=gp81++[1354]
def gm86:List (Nat×Nat):=removePairs 1354 (gm81.filter (ordered (1354,1)))
def gp87:List Nat:=gp81++[1361]
def gm87:List (Nat×Nat):=removePairs 1361 (gm81.filter (ordered (1361,1)))
def gp88:List Nat:=gp81++[1364]
def gm88:List (Nat×Nat):=removePairs 1364 (gm81.filter (ordered (1364,1)))
def gp89:List Nat:=gp81++[2218]
def gm89:List (Nat×Nat):=removePairs 2218 (gm81.filter (ordered (2218,1)))
def gp90:List Nat:=gp81++[2378]
def gm90:List (Nat×Nat):=removePairs 2378 (gm81.filter (ordered (2378,1)))
def gp91:List Nat:=gp81++[2386]
def gm91:List (Nat×Nat):=removePairs 2386 (gm81.filter (ordered (2386,1)))
def gp92:List Nat:=gp81++[2602]
def gm92:List (Nat×Nat):=removePairs 2602 (gm81.filter (ordered (2602,1)))
def gp93:List Nat:=gp81++[2642]
def gm93:List (Nat×Nat):=removePairs 2642 (gm81.filter (ordered (2642,1)))
def gp94:List Nat:=gp81++[2644]
def gm94:List (Nat×Nat):=removePairs 2644 (gm81.filter (ordered (2644,1)))
def gp95:List Nat:=gp81++[2698]
def gm95:List (Nat×Nat):=removePairs 2698 (gm81.filter (ordered (2698,1)))
def gp96:List Nat:=gp81++[2708]
def gm96:List (Nat×Nat):=removePairs 2708 (gm81.filter (ordered (2708,1)))
def gp97:List Nat:=gp81++[2722]
def gm97:List (Nat×Nat):=removePairs 2722 (gm81.filter (ordered (2722,1)))
def gp98:List Nat:=gp81++[2728]
def gm98:List (Nat×Nat):=removePairs 2728 (gm81.filter (ordered (2728,1)))
def gp99:List Nat:=gp7++[1321]
def gm99:List (Nat×Nat):=removePairs 1321 (gm7.filter (ordered (1321,1)))
def gp100:List Nat:=gp7++[1322]
def gm100:List (Nat×Nat):=removePairs 1322 (gm7.filter (ordered (1322,1)))
def gp101:List Nat:=gp7++[1349]
def gm101:List (Nat×Nat):=removePairs 1349 (gm7.filter (ordered (1349,1)))
def gp102:List Nat:=gp7++[1354]
def gm102:List (Nat×Nat):=removePairs 1354 (gm7.filter (ordered (1354,1)))
def gp103:List Nat:=gp7++[1361]
def gm103:List (Nat×Nat):=removePairs 1361 (gm7.filter (ordered (1361,1)))
def gp104:List Nat:=gp7++[1364]
def gm104:List (Nat×Nat):=removePairs 1364 (gm7.filter (ordered (1364,1)))
def gp105:List Nat:=gp7++[2218]
def gm105:List (Nat×Nat):=removePairs 2218 (gm7.filter (ordered (2218,1)))
def gp106:List Nat:=gp7++[2378]
def gm106:List (Nat×Nat):=removePairs 2378 (gm7.filter (ordered (2378,1)))
def gp107:List Nat:=gp7++[2386]
def gm107:List (Nat×Nat):=removePairs 2386 (gm7.filter (ordered (2386,1)))
def gp108:List Nat:=gp7++[2602]
def gm108:List (Nat×Nat):=removePairs 2602 (gm7.filter (ordered (2602,1)))
def gp109:List Nat:=gp7++[2642]
def gm109:List (Nat×Nat):=removePairs 2642 (gm7.filter (ordered (2642,1)))
def gp110:List Nat:=gp7++[2644]
def gm110:List (Nat×Nat):=removePairs 2644 (gm7.filter (ordered (2644,1)))
def gp111:List Nat:=gp7++[2698]
def gm111:List (Nat×Nat):=removePairs 2698 (gm7.filter (ordered (2698,1)))
def gp112:List Nat:=gp7++[2708]
def gm112:List (Nat×Nat):=removePairs 2708 (gm7.filter (ordered (2708,1)))
def gp113:List Nat:=gp7++[2722]
def gm113:List (Nat×Nat):=removePairs 2722 (gm7.filter (ordered (2722,1)))
def gp114:List Nat:=gp7++[2728]
def gm114:List (Nat×Nat):=removePairs 2728 (gm7.filter (ordered (2728,1)))
def gp115:List Nat:=preCols 12 1 3
def gm115:List (Nat×Nat):=removeSingles (lowData data12 2)
def gp116:List Nat:=preCols 12 2 1
def gm116:List (Nat×Nat):=removeSingles (lowData data12 1)
def gp117:List Nat:=gp116++[341]
def gm117:List (Nat×Nat):=removePairs 341 (gm116.filter (ordered (341,1)))
def gp118:List Nat:=gp116++[661]
def gm118:List (Nat×Nat):=removePairs 661 (gm116.filter (ordered (661,1)))
def gp119:List Nat:=gp118++[682]
def gm119:List (Nat×Nat):=removePairs 682 (gm118.filter (ordered (682,1)))
def gp120:List Nat:=gp118++[1321]
def gm120:List (Nat×Nat):=removePairs 1321 (gm118.filter (ordered (1321,1)))
def gp121:List Nat:=gp118++[1322]
def gm121:List (Nat×Nat):=removePairs 1322 (gm118.filter (ordered (1322,1)))
def gp122:List Nat:=gp118++[1354]
def gm122:List (Nat×Nat):=removePairs 1354 (gm118.filter (ordered (1354,1)))
def gp123:List Nat:=gp118++[2218]
def gm123:List (Nat×Nat):=removePairs 2218 (gm118.filter (ordered (2218,1)))
def gp124:List Nat:=gp118++[2378]
def gm124:List (Nat×Nat):=removePairs 2378 (gm118.filter (ordered (2378,1)))
def gp125:List Nat:=gp118++[2386]
def gm125:List (Nat×Nat):=removePairs 2386 (gm118.filter (ordered (2386,1)))
def gp126:List Nat:=gp118++[2602]
def gm126:List (Nat×Nat):=removePairs 2602 (gm118.filter (ordered (2602,1)))
def gp127:List Nat:=gp118++[2698]
def gm127:List (Nat×Nat):=removePairs 2698 (gm118.filter (ordered (2698,1)))
def gp128:List Nat:=gp118++[2722]
def gm128:List (Nat×Nat):=removePairs 2722 (gm118.filter (ordered (2722,1)))
def gp129:List Nat:=gp118++[2728]
def gm129:List (Nat×Nat):=removePairs 2728 (gm118.filter (ordered (2728,1)))
def gp130:List Nat:=gp116++[677]
def gm130:List (Nat×Nat):=removePairs 677 (gm116.filter (ordered (677,1)))
def gp131:List Nat:=gp130++[682]
def gm131:List (Nat×Nat):=removePairs 682 (gm130.filter (ordered (682,1)))
def gp132:List Nat:=gp130++[1322]
def gm132:List (Nat×Nat):=removePairs 1322 (gm130.filter (ordered (1322,1)))
def gp133:List Nat:=gp130++[1354]
def gm133:List (Nat×Nat):=removePairs 1354 (gm130.filter (ordered (1354,1)))
def gp134:List Nat:=gp130++[1361]
def gm134:List (Nat×Nat):=removePairs 1361 (gm130.filter (ordered (1361,1)))
def gp135:List Nat:=gp130++[1364]
def gm135:List (Nat×Nat):=removePairs 1364 (gm130.filter (ordered (1364,1)))
def gp136:List Nat:=gp130++[2218]
def gm136:List (Nat×Nat):=removePairs 2218 (gm130.filter (ordered (2218,1)))
def gp137:List Nat:=gp130++[2378]
def gm137:List (Nat×Nat):=removePairs 2378 (gm130.filter (ordered (2378,1)))
def gp138:List Nat:=gp130++[2386]
def gm138:List (Nat×Nat):=removePairs 2386 (gm130.filter (ordered (2386,1)))
def gp139:List Nat:=gp130++[2602]
def gm139:List (Nat×Nat):=removePairs 2602 (gm130.filter (ordered (2602,1)))
def gp140:List Nat:=gp130++[2642]
def gm140:List (Nat×Nat):=removePairs 2642 (gm130.filter (ordered (2642,1)))
def gp141:List Nat:=gp130++[2698]
def gm141:List (Nat×Nat):=removePairs 2698 (gm130.filter (ordered (2698,1)))
def gp142:List Nat:=gp130++[2722]
def gm142:List (Nat×Nat):=removePairs 2722 (gm130.filter (ordered (2722,1)))
def gp143:List Nat:=gp130++[2728]
def gm143:List (Nat×Nat):=removePairs 2728 (gm130.filter (ordered (2728,1)))
def gp144:List Nat:=gp116++[682]
def gm144:List (Nat×Nat):=removePairs 682 (gm116.filter (ordered (682,1)))
def gp145:List Nat:=gp144++[682]
def gm145:List (Nat×Nat):=removePairs 682 (gm144.filter (ordered (682,1)))
def gp146:List Nat:=gp144++[1109]
def gm146:List (Nat×Nat):=removePairs 1109 (gm144.filter (ordered (1109,1)))
def gp147:List Nat:=gp144++[1189]
def gm147:List (Nat×Nat):=removePairs 1189 (gm144.filter (ordered (1189,1)))
def gp148:List Nat:=gp144++[1193]
def gm148:List (Nat×Nat):=removePairs 1193 (gm144.filter (ordered (1193,1)))
def gp149:List Nat:=gp144++[1301]
def gm149:List (Nat×Nat):=removePairs 1301 (gm144.filter (ordered (1301,1)))
def gp150:List Nat:=gp144++[1321]
def gm150:List (Nat×Nat):=removePairs 1321 (gm144.filter (ordered (1321,1)))
def gp151:List Nat:=gp144++[1322]
def gm151:List (Nat×Nat):=removePairs 1322 (gm144.filter (ordered (1322,1)))
def gp152:List Nat:=gp144++[1349]
def gm152:List (Nat×Nat):=removePairs 1349 (gm144.filter (ordered (1349,1)))
def gp153:List Nat:=gp144++[1354]
def gm153:List (Nat×Nat):=removePairs 1354 (gm144.filter (ordered (1354,1)))
def gp154:List Nat:=gp144++[1361]
def gm154:List (Nat×Nat):=removePairs 1361 (gm144.filter (ordered (1361,1)))
def gp155:List Nat:=gp144++[1364]
def gm155:List (Nat×Nat):=removePairs 1364 (gm144.filter (ordered (1364,1)))
def gp156:List Nat:=gp144++[2218]
def gm156:List (Nat×Nat):=removePairs 2218 (gm144.filter (ordered (2218,1)))
def gp157:List Nat:=gp144++[2378]
def gm157:List (Nat×Nat):=removePairs 2378 (gm144.filter (ordered (2378,1)))
def gp158:List Nat:=gp144++[2386]
def gm158:List (Nat×Nat):=removePairs 2386 (gm144.filter (ordered (2386,1)))
def gp159:List Nat:=gp144++[2602]
def gm159:List (Nat×Nat):=removePairs 2602 (gm144.filter (ordered (2602,1)))
def gp160:List Nat:=gp144++[2642]
def gm160:List (Nat×Nat):=removePairs 2642 (gm144.filter (ordered (2642,1)))
def gp161:List Nat:=gp144++[2644]
def gm161:List (Nat×Nat):=removePairs 2644 (gm144.filter (ordered (2644,1)))
def gp162:List Nat:=gp144++[2698]
def gm162:List (Nat×Nat):=removePairs 2698 (gm144.filter (ordered (2698,1)))
def gp163:List Nat:=gp144++[2708]
def gm163:List (Nat×Nat):=removePairs 2708 (gm144.filter (ordered (2708,1)))
def gp164:List Nat:=gp144++[2722]
def gm164:List (Nat×Nat):=removePairs 2722 (gm144.filter (ordered (2722,1)))
def gp165:List Nat:=gp144++[2728]
def gm165:List (Nat×Nat):=removePairs 2728 (gm144.filter (ordered (2728,1)))
def gp166:List Nat:=gp116++[1109]
def gm166:List (Nat×Nat):=removePairs 1109 (gm116.filter (ordered (1109,1)))
def gp167:List Nat:=gp116++[1189]
def gm167:List (Nat×Nat):=removePairs 1189 (gm116.filter (ordered (1189,1)))
def gp168:List Nat:=gp167++[1354]
def gm168:List (Nat×Nat):=removePairs 1354 (gm167.filter (ordered (1354,1)))
def gp169:List Nat:=gp167++[2218]
def gm169:List (Nat×Nat):=removePairs 2218 (gm167.filter (ordered (2218,1)))
def gp170:List Nat:=gp167++[2378]
def gm170:List (Nat×Nat):=removePairs 2378 (gm167.filter (ordered (2378,1)))
def gp171:List Nat:=gp167++[2386]
def gm171:List (Nat×Nat):=removePairs 2386 (gm167.filter (ordered (2386,1)))
def gp172:List Nat:=gp167++[2602]
def gm172:List (Nat×Nat):=removePairs 2602 (gm167.filter (ordered (2602,1)))
def gp173:List Nat:=gp167++[2642]
def gm173:List (Nat×Nat):=removePairs 2642 (gm167.filter (ordered (2642,1)))
def gp174:List Nat:=gp167++[2644]
def gm174:List (Nat×Nat):=removePairs 2644 (gm167.filter (ordered (2644,1)))
def gp175:List Nat:=gp167++[2698]
def gm175:List (Nat×Nat):=removePairs 2698 (gm167.filter (ordered (2698,1)))
def gp176:List Nat:=gp167++[2722]
def gm176:List (Nat×Nat):=removePairs 2722 (gm167.filter (ordered (2722,1)))
def gp177:List Nat:=gp167++[2728]
def gm177:List (Nat×Nat):=removePairs 2728 (gm167.filter (ordered (2728,1)))
def gp178:List Nat:=gp116++[1193]
def gm178:List (Nat×Nat):=removePairs 1193 (gm116.filter (ordered (1193,1)))
def gp179:List Nat:=gp178++[1364]
def gm179:List (Nat×Nat):=removePairs 1364 (gm178.filter (ordered (1364,1)))
def gp180:List Nat:=gp178++[2218]
def gm180:List (Nat×Nat):=removePairs 2218 (gm178.filter (ordered (2218,1)))
def gp181:List Nat:=gp178++[2378]
def gm181:List (Nat×Nat):=removePairs 2378 (gm178.filter (ordered (2378,1)))
def gp182:List Nat:=gp178++[2386]
def gm182:List (Nat×Nat):=removePairs 2386 (gm178.filter (ordered (2386,1)))
def gp183:List Nat:=gp178++[2602]
def gm183:List (Nat×Nat):=removePairs 2602 (gm178.filter (ordered (2602,1)))
def gp184:List Nat:=gp178++[2642]
def gm184:List (Nat×Nat):=removePairs 2642 (gm178.filter (ordered (2642,1)))
def gp185:List Nat:=gp178++[2644]
def gm185:List (Nat×Nat):=removePairs 2644 (gm178.filter (ordered (2644,1)))
def gp186:List Nat:=gp178++[2698]
def gm186:List (Nat×Nat):=removePairs 2698 (gm178.filter (ordered (2698,1)))
def gp187:List Nat:=gp178++[2708]
def gm187:List (Nat×Nat):=removePairs 2708 (gm178.filter (ordered (2708,1)))
def gp188:List Nat:=gp178++[2722]
def gm188:List (Nat×Nat):=removePairs 2722 (gm178.filter (ordered (2722,1)))
def gp189:List Nat:=gp178++[2728]
def gm189:List (Nat×Nat):=removePairs 2728 (gm178.filter (ordered (2728,1)))
def gp190:List Nat:=gp116++[1301]
def gm190:List (Nat×Nat):=removePairs 1301 (gm116.filter (ordered (1301,1)))
def gp191:List Nat:=gp116++[1321]
def gm191:List (Nat×Nat):=removePairs 1321 (gm116.filter (ordered (1321,1)))
def gp192:List Nat:=gp116++[1322]
def gm192:List (Nat×Nat):=removePairs 1322 (gm116.filter (ordered (1322,1)))
def gp193:List Nat:=gp116++[1349]
def gm193:List (Nat×Nat):=removePairs 1349 (gm116.filter (ordered (1349,1)))
def gp194:List Nat:=gp116++[1354]
def gm194:List (Nat×Nat):=removePairs 1354 (gm116.filter (ordered (1354,1)))
def gp195:List Nat:=gp116++[1361]
def gm195:List (Nat×Nat):=removePairs 1361 (gm116.filter (ordered (1361,1)))
def gp196:List Nat:=gp116++[1364]
def gm196:List (Nat×Nat):=removePairs 1364 (gm116.filter (ordered (1364,1)))
def gp197:List Nat:=gp116++[2218]
def gm197:List (Nat×Nat):=removePairs 2218 (gm116.filter (ordered (2218,1)))
def gp198:List Nat:=gp116++[2378]
def gm198:List (Nat×Nat):=removePairs 2378 (gm116.filter (ordered (2378,1)))
def gp199:List Nat:=gp116++[2386]
def gm199:List (Nat×Nat):=removePairs 2386 (gm116.filter (ordered (2386,1)))
def gp200:List Nat:=gp116++[2602]
def gm200:List (Nat×Nat):=removePairs 2602 (gm116.filter (ordered (2602,1)))
def gp201:List Nat:=gp116++[2642]
def gm201:List (Nat×Nat):=removePairs 2642 (gm116.filter (ordered (2642,1)))
def gp202:List Nat:=gp116++[2644]
def gm202:List (Nat×Nat):=removePairs 2644 (gm116.filter (ordered (2644,1)))
def gp203:List Nat:=gp116++[2698]
def gm203:List (Nat×Nat):=removePairs 2698 (gm116.filter (ordered (2698,1)))
def gp204:List Nat:=gp116++[2708]
def gm204:List (Nat×Nat):=removePairs 2708 (gm116.filter (ordered (2708,1)))
def gp205:List Nat:=gp116++[2722]
def gm205:List (Nat×Nat):=removePairs 2722 (gm116.filter (ordered (2722,1)))
def gp206:List Nat:=gp116++[2728]
def gm206:List (Nat×Nat):=removePairs 2728 (gm116.filter (ordered (2728,1)))
def gp207:List Nat:=preCols 12 2 2
def gm207:List (Nat×Nat):=removeSingles (lowData data12 2)
def gp208:List Nat:=gp207++[341]
def gm208:List (Nat×Nat):=removePairs 341 (gm207.filter (ordered (341,1)))
def gp209:List Nat:=gp207++[661]
def gm209:List (Nat×Nat):=removePairs 661 (gm207.filter (ordered (661,1)))
def gp210:List Nat:=gp207++[677]
def gm210:List (Nat×Nat):=removePairs 677 (gm207.filter (ordered (677,1)))
def gp211:List Nat:=gp207++[682]
def gm211:List (Nat×Nat):=removePairs 682 (gm207.filter (ordered (682,1)))
def gp212:List Nat:=gp207++[1109]
def gm212:List (Nat×Nat):=removePairs 1109 (gm207.filter (ordered (1109,1)))
def gp213:List Nat:=gp207++[1189]
def gm213:List (Nat×Nat):=removePairs 1189 (gm207.filter (ordered (1189,1)))
def gp214:List Nat:=gp207++[1193]
def gm214:List (Nat×Nat):=removePairs 1193 (gm207.filter (ordered (1193,1)))
def gp215:List Nat:=gp207++[1301]
def gm215:List (Nat×Nat):=removePairs 1301 (gm207.filter (ordered (1301,1)))
def gp216:List Nat:=gp207++[1321]
def gm216:List (Nat×Nat):=removePairs 1321 (gm207.filter (ordered (1321,1)))
def gp217:List Nat:=gp207++[1322]
def gm217:List (Nat×Nat):=removePairs 1322 (gm207.filter (ordered (1322,1)))
def gp218:List Nat:=gp207++[1349]
def gm218:List (Nat×Nat):=removePairs 1349 (gm207.filter (ordered (1349,1)))
def gp219:List Nat:=gp207++[1354]
def gm219:List (Nat×Nat):=removePairs 1354 (gm207.filter (ordered (1354,1)))
def gp220:List Nat:=gp207++[1361]
def gm220:List (Nat×Nat):=removePairs 1361 (gm207.filter (ordered (1361,1)))
def gp221:List Nat:=gp207++[1364]
def gm221:List (Nat×Nat):=removePairs 1364 (gm207.filter (ordered (1364,1)))
def gp222:List Nat:=gp207++[2218]
def gm222:List (Nat×Nat):=removePairs 2218 (gm207.filter (ordered (2218,1)))
def gp223:List Nat:=gp207++[2378]
def gm223:List (Nat×Nat):=removePairs 2378 (gm207.filter (ordered (2378,1)))
def gp224:List Nat:=gp207++[2386]
def gm224:List (Nat×Nat):=removePairs 2386 (gm207.filter (ordered (2386,1)))
def gp225:List Nat:=gp207++[2602]
def gm225:List (Nat×Nat):=removePairs 2602 (gm207.filter (ordered (2602,1)))
def gp226:List Nat:=gp207++[2642]
def gm226:List (Nat×Nat):=removePairs 2642 (gm207.filter (ordered (2642,1)))
def gp227:List Nat:=gp207++[2644]
def gm227:List (Nat×Nat):=removePairs 2644 (gm207.filter (ordered (2644,1)))
def gp228:List Nat:=gp207++[2698]
def gm228:List (Nat×Nat):=removePairs 2698 (gm207.filter (ordered (2698,1)))
def gp229:List Nat:=gp207++[2708]
def gm229:List (Nat×Nat):=removePairs 2708 (gm207.filter (ordered (2708,1)))
def gp230:List Nat:=gp207++[2722]
def gm230:List (Nat×Nat):=removePairs 2722 (gm207.filter (ordered (2722,1)))
def gp231:List Nat:=gp207++[2728]
def gm231:List (Nat×Nat):=removePairs 2728 (gm207.filter (ordered (2728,1)))
def gp232:List Nat:=preCols 12 2 3
def gm232:List (Nat×Nat):=removeSingles (lowData data12 3)
def gp233:List Nat:=preCols 12 3 0
def gm233:List (Nat×Nat):=removeSingles (lowData data12 1)
def gp234:List Nat:=gp233++[682]
def gm234:List (Nat×Nat):=removePairs 682 (gm233.filter (ordered (682,1)))
def gp235:List Nat:=gp233++[2218]
def gm235:List (Nat×Nat):=removePairs 2218 (gm233.filter (ordered (2218,1)))
def gp236:List Nat:=gp233++[2602]
def gm236:List (Nat×Nat):=removePairs 2602 (gm233.filter (ordered (2602,1)))
def gp237:List Nat:=gp233++[2698]
def gm237:List (Nat×Nat):=removePairs 2698 (gm233.filter (ordered (2698,1)))
def gp238:List Nat:=gp233++[2722]
def gm238:List (Nat×Nat):=removePairs 2722 (gm233.filter (ordered (2722,1)))
def gp239:List Nat:=gp233++[2728]
def gm239:List (Nat×Nat):=removePairs 2728 (gm233.filter (ordered (2728,1)))
def gp240:List Nat:=preCols 12 3 1
def gm240:List (Nat×Nat):=removeSingles (lowData data12 2)
def gp241:List Nat:=preCols 12 3 2
def gm241:List (Nat×Nat):=removeSingles (lowData data12 3)
def gp242:List Nat:=preCols 12 3 3
def gm242:List (Nat×Nat):=removeSingles (lowData data12 4)
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub1 : pavoidSubtree 5 5 gp1 gm1 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub2 : pavoidSubtree 5 5 gp2 gm2 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub3 : pavoidSubtree 5 5 gp3 gm3 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub4 : pavoidSubtree 5 5 gp4 gm4 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub5 : pavoidSubtree 5 5 gp5 gm5 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub6 : pavoidSubtree 5 5 gp6 gm6 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub9 : pavoidSubtree 4 4 gp9 gm9 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub10 : pavoidSubtree 4 4 gp10 gm10 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub11 : pavoidSubtree 4 4 gp11 gm11 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub12 : pavoidSubtree 4 4 gp12 gm12 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub13 : pavoidSubtree 4 4 gp13 gm13 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub14 : pavoidSubtree 4 4 gp14 gm14 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub15 : pavoidSubtree 4 4 gp15 gm15 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub16 : pavoidSubtree 4 4 gp16 gm16 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub17 : pavoidSubtree 4 4 gp17 gm17 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub18 : pavoidSubtree 4 4 gp18 gm18 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub19 : pavoidSubtree 4 4 gp19 gm19 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub20 : pavoidSubtree 4 4 gp20 gm20 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub21 : pavoidSubtree 4 4 gp21 gm21 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub22 : pavoidSubtree 4 4 gp22 gm22 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub23 : pavoidSubtree 4 4 gp23 gm23 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub24 : pavoidSubtree 4 4 gp24 gm24 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub25 : pavoidSubtree 4 4 gp25 gm25 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub26 : pavoidSubtree 4 4 gp26 gm26 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub27 : pavoidSubtree 4 4 gp27 gm27 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub28 : pavoidSubtree 4 4 gp28 gm28 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub29 : pavoidSubtree 4 4 gp29 gm29 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub30 : pavoidSubtree 4 4 gp30 gm30 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub31 : pavoidSubtree 4 4 gp31 gm31 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub32 : pavoidSubtree 4 4 gp32 gm32 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub34 : pavoidSubtree 4 4 gp34 gm34 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub35 : pavoidSubtree 4 4 gp35 gm35 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub36 : pavoidSubtree 4 4 gp36 gm36 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub37 : pavoidSubtree 4 4 gp37 gm37 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub38 : pavoidSubtree 4 4 gp38 gm38 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub39 : pavoidSubtree 4 4 gp39 gm39 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub40 : pavoidSubtree 4 4 gp40 gm40 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub41 : pavoidSubtree 4 4 gp41 gm41 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub42 : pavoidSubtree 4 4 gp42 gm42 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub43 : pavoidSubtree 4 4 gp43 gm43 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub44 : pavoidSubtree 4 4 gp44 gm44 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub45 : pavoidSubtree 4 4 gp45 gm45 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub47 : pavoidSubtree 4 4 gp47 gm47 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub48 : pavoidSubtree 4 4 gp48 gm48 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub49 : pavoidSubtree 4 4 gp49 gm49 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub50 : pavoidSubtree 4 4 gp50 gm50 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub51 : pavoidSubtree 4 4 gp51 gm51 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub52 : pavoidSubtree 4 4 gp52 gm52 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub53 : pavoidSubtree 4 4 gp53 gm53 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub54 : pavoidSubtree 4 4 gp54 gm54 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub55 : pavoidSubtree 4 4 gp55 gm55 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub56 : pavoidSubtree 4 4 gp56 gm56 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub57 : pavoidSubtree 5 5 gp57 gm57 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub59 : pavoidSubtree 4 4 gp59 gm59 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub60 : pavoidSubtree 4 4 gp60 gm60 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub61 : pavoidSubtree 4 4 gp61 gm61 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub62 : pavoidSubtree 4 4 gp62 gm62 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub63 : pavoidSubtree 4 4 gp63 gm63 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub64 : pavoidSubtree 4 4 gp64 gm64 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub65 : pavoidSubtree 4 4 gp65 gm65 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub66 : pavoidSubtree 4 4 gp66 gm66 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub67 : pavoidSubtree 4 4 gp67 gm67 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub68 : pavoidSubtree 4 4 gp68 gm68 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub69 : pavoidSubtree 4 4 gp69 gm69 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub70 : pavoidSubtree 4 4 gp70 gm70 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub71 : pavoidSubtree 4 4 gp71 gm71 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub72 : pavoidSubtree 4 4 gp72 gm72 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub73 : pavoidSubtree 4 4 gp73 gm73 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub74 : pavoidSubtree 4 4 gp74 gm74 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub75 : pavoidSubtree 4 4 gp75 gm75 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub76 : pavoidSubtree 4 4 gp76 gm76 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub77 : pavoidSubtree 4 4 gp77 gm77 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub78 : pavoidSubtree 4 4 gp78 gm78 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub79 : pavoidSubtree 5 5 gp79 gm79 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub80 : pavoidSubtree 5 5 gp80 gm80 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub82 : pavoidSubtree 4 4 gp82 gm82 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub83 : pavoidSubtree 4 4 gp83 gm83 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub84 : pavoidSubtree 4 4 gp84 gm84 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub85 : pavoidSubtree 4 4 gp85 gm85 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub86 : pavoidSubtree 4 4 gp86 gm86 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub87 : pavoidSubtree 4 4 gp87 gm87 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub88 : pavoidSubtree 4 4 gp88 gm88 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub89 : pavoidSubtree 4 4 gp89 gm89 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub90 : pavoidSubtree 4 4 gp90 gm90 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub91 : pavoidSubtree 4 4 gp91 gm91 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub92 : pavoidSubtree 4 4 gp92 gm92 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub93 : pavoidSubtree 4 4 gp93 gm93 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub94 : pavoidSubtree 4 4 gp94 gm94 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub95 : pavoidSubtree 4 4 gp95 gm95 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub96 : pavoidSubtree 4 4 gp96 gm96 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub97 : pavoidSubtree 4 4 gp97 gm97 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub98 : pavoidSubtree 4 4 gp98 gm98 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub99 : pavoidSubtree 5 5 gp99 gm99 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub100 : pavoidSubtree 5 5 gp100 gm100 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub101 : pavoidSubtree 5 5 gp101 gm101 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub102 : pavoidSubtree 5 5 gp102 gm102 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub103 : pavoidSubtree 5 5 gp103 gm103 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub104 : pavoidSubtree 5 5 gp104 gm104 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub105 : pavoidSubtree 5 5 gp105 gm105 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub106 : pavoidSubtree 5 5 gp106 gm106 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub107 : pavoidSubtree 5 5 gp107 gm107 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub108 : pavoidSubtree 5 5 gp108 gm108 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub109 : pavoidSubtree 5 5 gp109 gm109 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub110 : pavoidSubtree 5 5 gp110 gm110 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub111 : pavoidSubtree 5 5 gp111 gm111 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub112 : pavoidSubtree 5 5 gp112 gm112 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub113 : pavoidSubtree 5 5 gp113 gm113 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub114 : pavoidSubtree 5 5 gp114 gm114 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub115 : pavoidSubtree 5 6 gp115 gm115 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub117 : pavoidSubtree 5 5 gp117 gm117 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub119 : pavoidSubtree 4 4 gp119 gm119 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub120 : pavoidSubtree 4 4 gp120 gm120 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub121 : pavoidSubtree 4 4 gp121 gm121 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub122 : pavoidSubtree 4 4 gp122 gm122 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub123 : pavoidSubtree 4 4 gp123 gm123 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub124 : pavoidSubtree 4 4 gp124 gm124 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub125 : pavoidSubtree 4 4 gp125 gm125 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub126 : pavoidSubtree 4 4 gp126 gm126 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub127 : pavoidSubtree 4 4 gp127 gm127 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub128 : pavoidSubtree 4 4 gp128 gm128 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub129 : pavoidSubtree 4 4 gp129 gm129 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub131 : pavoidSubtree 4 4 gp131 gm131 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub132 : pavoidSubtree 4 4 gp132 gm132 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub133 : pavoidSubtree 4 4 gp133 gm133 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub134 : pavoidSubtree 4 4 gp134 gm134 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub135 : pavoidSubtree 4 4 gp135 gm135 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub136 : pavoidSubtree 4 4 gp136 gm136 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub137 : pavoidSubtree 4 4 gp137 gm137 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub138 : pavoidSubtree 4 4 gp138 gm138 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub139 : pavoidSubtree 4 4 gp139 gm139 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub140 : pavoidSubtree 4 4 gp140 gm140 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub141 : pavoidSubtree 4 4 gp141 gm141 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub142 : pavoidSubtree 4 4 gp142 gm142 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub143 : pavoidSubtree 4 4 gp143 gm143 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub145 : pavoidSubtree 4 4 gp145 gm145 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub146 : pavoidSubtree 4 4 gp146 gm146 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub147 : pavoidSubtree 4 4 gp147 gm147 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub148 : pavoidSubtree 4 4 gp148 gm148 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub149 : pavoidSubtree 4 4 gp149 gm149 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub150 : pavoidSubtree 4 4 gp150 gm150 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub151 : pavoidSubtree 4 4 gp151 gm151 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub152 : pavoidSubtree 4 4 gp152 gm152 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub153 : pavoidSubtree 4 4 gp153 gm153 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub154 : pavoidSubtree 4 4 gp154 gm154 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub155 : pavoidSubtree 4 4 gp155 gm155 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub156 : pavoidSubtree 4 4 gp156 gm156 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub157 : pavoidSubtree 4 4 gp157 gm157 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub158 : pavoidSubtree 4 4 gp158 gm158 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub159 : pavoidSubtree 4 4 gp159 gm159 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub160 : pavoidSubtree 4 4 gp160 gm160 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub161 : pavoidSubtree 4 4 gp161 gm161 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub162 : pavoidSubtree 4 4 gp162 gm162 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub163 : pavoidSubtree 4 4 gp163 gm163 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub164 : pavoidSubtree 4 4 gp164 gm164 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub165 : pavoidSubtree 4 4 gp165 gm165 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub166 : pavoidSubtree 5 5 gp166 gm166 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub168 : pavoidSubtree 4 4 gp168 gm168 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub169 : pavoidSubtree 4 4 gp169 gm169 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub170 : pavoidSubtree 4 4 gp170 gm170 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub171 : pavoidSubtree 4 4 gp171 gm171 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub172 : pavoidSubtree 4 4 gp172 gm172 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub173 : pavoidSubtree 4 4 gp173 gm173 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub174 : pavoidSubtree 4 4 gp174 gm174 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub175 : pavoidSubtree 4 4 gp175 gm175 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub176 : pavoidSubtree 4 4 gp176 gm176 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub177 : pavoidSubtree 4 4 gp177 gm177 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub179 : pavoidSubtree 4 4 gp179 gm179 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub180 : pavoidSubtree 4 4 gp180 gm180 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub181 : pavoidSubtree 4 4 gp181 gm181 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub182 : pavoidSubtree 4 4 gp182 gm182 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub183 : pavoidSubtree 4 4 gp183 gm183 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub184 : pavoidSubtree 4 4 gp184 gm184 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub185 : pavoidSubtree 4 4 gp185 gm185 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub186 : pavoidSubtree 4 4 gp186 gm186 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub187 : pavoidSubtree 4 4 gp187 gm187 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub188 : pavoidSubtree 4 4 gp188 gm188 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub189 : pavoidSubtree 4 4 gp189 gm189 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub190 : pavoidSubtree 5 5 gp190 gm190 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub191 : pavoidSubtree 5 5 gp191 gm191 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub192 : pavoidSubtree 5 5 gp192 gm192 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub193 : pavoidSubtree 5 5 gp193 gm193 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub194 : pavoidSubtree 5 5 gp194 gm194 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub195 : pavoidSubtree 5 5 gp195 gm195 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub196 : pavoidSubtree 5 5 gp196 gm196 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub197 : pavoidSubtree 5 5 gp197 gm197 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub198 : pavoidSubtree 5 5 gp198 gm198 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub199 : pavoidSubtree 5 5 gp199 gm199 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub200 : pavoidSubtree 5 5 gp200 gm200 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub201 : pavoidSubtree 5 5 gp201 gm201 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub202 : pavoidSubtree 5 5 gp202 gm202 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub203 : pavoidSubtree 5 5 gp203 gm203 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub204 : pavoidSubtree 5 5 gp204 gm204 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub205 : pavoidSubtree 5 5 gp205 gm205 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub206 : pavoidSubtree 5 5 gp206 gm206 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub208 : pavoidSubtree 4 5 gp208 gm208 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub209 : pavoidSubtree 4 5 gp209 gm209 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub210 : pavoidSubtree 4 5 gp210 gm210 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub211 : pavoidSubtree 4 5 gp211 gm211 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub212 : pavoidSubtree 4 5 gp212 gm212 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub213 : pavoidSubtree 4 5 gp213 gm213 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub214 : pavoidSubtree 4 5 gp214 gm214 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub215 : pavoidSubtree 4 5 gp215 gm215 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub216 : pavoidSubtree 4 5 gp216 gm216 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub217 : pavoidSubtree 4 5 gp217 gm217 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub218 : pavoidSubtree 4 5 gp218 gm218 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub219 : pavoidSubtree 4 5 gp219 gm219 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub220 : pavoidSubtree 4 5 gp220 gm220 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub221 : pavoidSubtree 4 5 gp221 gm221 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub222 : pavoidSubtree 4 5 gp222 gm222 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub223 : pavoidSubtree 4 5 gp223 gm223 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub224 : pavoidSubtree 4 5 gp224 gm224 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub225 : pavoidSubtree 4 5 gp225 gm225 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub226 : pavoidSubtree 4 5 gp226 gm226 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub227 : pavoidSubtree 4 5 gp227 gm227 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub228 : pavoidSubtree 4 5 gp228 gm228 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub229 : pavoidSubtree 4 5 gp229 gm229 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub230 : pavoidSubtree 4 5 gp230 gm230 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub231 : pavoidSubtree 4 5 gp231 gm231 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub232 : pavoidSubtree 4 6 gp232 gm232 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub234 : pavoidSubtree 5 5 gp234 gm234 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub235 : pavoidSubtree 5 5 gp235 gm235 := by apply pavoid_of_check; decide
end BEightCycle
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub236 : pavoidSubtree 5 5 gp236 gm236 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub237 : pavoidSubtree 5 5 gp237 gm237 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub238 : pavoidSubtree 5 5 gp238 gm238 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub239 : pavoidSubtree 5 5 gp239 gm239 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub240 : pavoidSubtree 5 6 gp240 gm240 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub241 : pavoidSubtree 4 6 gp241 gm241 := by apply pavoid_of_check; decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem gsub242 : pavoidSubtree 3 6 gp242 gm242 := by apply pavoid_of_check; decide
end BEightCycle
open Finset
open scoped Classical
namespace BEightCycle
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub233 : pavoidSubtree 6 6 gp233 gm233 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 6 6 gp233 gm233 = [(682,1),(2218,1),(2602,1),(2698,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub234
  · exact gsub235
  · exact gsub236
  · exact gsub237
  · exact gsub238
  · exact gsub239
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub207 : pavoidSubtree 5 6 gp207 gm207 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 6 gp207 gm207 = [(341,1),(661,1),(677,1),(682,1),(1109,1),(1189,1),(1193,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub208
  · exact gsub209
  · exact gsub210
  · exact gsub211
  · exact gsub212
  · exact gsub213
  · exact gsub214
  · exact gsub215
  · exact gsub216
  · exact gsub217
  · exact gsub218
  · exact gsub219
  · exact gsub220
  · exact gsub221
  · exact gsub222
  · exact gsub223
  · exact gsub224
  · exact gsub225
  · exact gsub226
  · exact gsub227
  · exact gsub228
  · exact gsub229
  · exact gsub230
  · exact gsub231
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub178 : pavoidSubtree 5 5 gp178 gm178 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp178 gm178 = [(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub179
  · exact gsub180
  · exact gsub181
  · exact gsub182
  · exact gsub183
  · exact gsub184
  · exact gsub185
  · exact gsub186
  · exact gsub187
  · exact gsub188
  · exact gsub189
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub167 : pavoidSubtree 5 5 gp167 gm167 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp167 gm167 = [(1354,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub168
  · exact gsub169
  · exact gsub170
  · exact gsub171
  · exact gsub172
  · exact gsub173
  · exact gsub174
  · exact gsub175
  · exact gsub176
  · exact gsub177
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub144 : pavoidSubtree 5 5 gp144 gm144 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp144 gm144 = [(682,1),(1109,1),(1189,1),(1193,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub145
  · exact gsub146
  · exact gsub147
  · exact gsub148
  · exact gsub149
  · exact gsub150
  · exact gsub151
  · exact gsub152
  · exact gsub153
  · exact gsub154
  · exact gsub155
  · exact gsub156
  · exact gsub157
  · exact gsub158
  · exact gsub159
  · exact gsub160
  · exact gsub161
  · exact gsub162
  · exact gsub163
  · exact gsub164
  · exact gsub165
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub130 : pavoidSubtree 5 5 gp130 gm130 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp130 gm130 = [(682,1),(1322,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2698,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub131
  · exact gsub132
  · exact gsub133
  · exact gsub134
  · exact gsub135
  · exact gsub136
  · exact gsub137
  · exact gsub138
  · exact gsub139
  · exact gsub140
  · exact gsub141
  · exact gsub142
  · exact gsub143
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub118 : pavoidSubtree 5 5 gp118 gm118 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp118 gm118 = [(682,1),(1321,1),(1322,1),(1354,1),(2218,1),(2378,1),(2386,1),(2602,1),(2698,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub119
  · exact gsub120
  · exact gsub121
  · exact gsub122
  · exact gsub123
  · exact gsub124
  · exact gsub125
  · exact gsub126
  · exact gsub127
  · exact gsub128
  · exact gsub129
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub116 : pavoidSubtree 6 6 gp116 gm116 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 6 6 gp116 gm116 = [(341,1),(661,1),(677,1),(682,1),(1109,1),(1189,1),(1193,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub117
  · exact gsub118
  · exact gsub130
  · exact gsub144
  · exact gsub166
  · exact gsub167
  · exact gsub178
  · exact gsub190
  · exact gsub191
  · exact gsub192
  · exact gsub193
  · exact gsub194
  · exact gsub195
  · exact gsub196
  · exact gsub197
  · exact gsub198
  · exact gsub199
  · exact gsub200
  · exact gsub201
  · exact gsub202
  · exact gsub203
  · exact gsub204
  · exact gsub205
  · exact gsub206
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub81 : pavoidSubtree 5 5 gp81 gm81 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp81 gm81 = [(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub82
  · exact gsub83
  · exact gsub84
  · exact gsub85
  · exact gsub86
  · exact gsub87
  · exact gsub88
  · exact gsub89
  · exact gsub90
  · exact gsub91
  · exact gsub92
  · exact gsub93
  · exact gsub94
  · exact gsub95
  · exact gsub96
  · exact gsub97
  · exact gsub98
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub58 : pavoidSubtree 5 5 gp58 gm58 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp58 gm58 = [(1109,1),(1189,1),(1193,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub59
  · exact gsub60
  · exact gsub61
  · exact gsub62
  · exact gsub63
  · exact gsub64
  · exact gsub65
  · exact gsub66
  · exact gsub67
  · exact gsub68
  · exact gsub69
  · exact gsub70
  · exact gsub71
  · exact gsub72
  · exact gsub73
  · exact gsub74
  · exact gsub75
  · exact gsub76
  · exact gsub77
  · exact gsub78
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub46 : pavoidSubtree 5 5 gp46 gm46 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp46 gm46 = [(1109,1),(1301,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2378,1),(2386,1),(2642,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub47
  · exact gsub48
  · exact gsub49
  · exact gsub50
  · exact gsub51
  · exact gsub52
  · exact gsub53
  · exact gsub54
  · exact gsub55
  · exact gsub56
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub33 : pavoidSubtree 5 5 gp33 gm33 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp33 gm33 = [(1109,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub34
  · exact gsub35
  · exact gsub36
  · exact gsub37
  · exact gsub38
  · exact gsub39
  · exact gsub40
  · exact gsub41
  · exact gsub42
  · exact gsub43
  · exact gsub44
  · exact gsub45
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub8 : pavoidSubtree 5 5 gp8 gm8 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 5 5 gp8 gm8 = [(341,1),(661,1),(677,1),(682,1),(1109,1),(1189,1),(1193,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub9
  · exact gsub10
  · exact gsub11
  · exact gsub12
  · exact gsub13
  · exact gsub14
  · exact gsub15
  · exact gsub16
  · exact gsub17
  · exact gsub18
  · exact gsub19
  · exact gsub20
  · exact gsub21
  · exact gsub22
  · exact gsub23
  · exact gsub24
  · exact gsub25
  · exact gsub26
  · exact gsub27
  · exact gsub28
  · exact gsub29
  · exact gsub30
  · exact gsub31
  · exact gsub32
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub7 : pavoidSubtree 6 6 gp7 gm7 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 6 6 gp7 gm7 = [(341,1),(661,1),(677,1),(682,1),(1109,1),(1189,1),(1193,1),(1301,1),(1321,1),(1322,1),(1349,1),(1354,1),(1361,1),(1364,1),(2218,1),(2378,1),(2386,1),(2602,1),(2642,1),(2644,1),(2698,1),(2708,1),(2722,1),(2728,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub8
  · exact gsub33
  · exact gsub46
  · exact gsub57
  · exact gsub58
  · exact gsub79
  · exact gsub80
  · exact gsub81
  · exact gsub99
  · exact gsub100
  · exact gsub101
  · exact gsub102
  · exact gsub103
  · exact gsub104
  · exact gsub105
  · exact gsub106
  · exact gsub107
  · exact gsub108
  · exact gsub109
  · exact gsub110
  · exact gsub111
  · exact gsub112
  · exact gsub113
  · exact gsub114
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem gsub0 : pavoidSubtree 6 6 gp0 gm0 := by
  apply pavoid_step
  intro v hv
  have he : stepChoices 12 6 6 gp0 gm0 = [(341,1),(1109,1),(1301,1),(1349,1),(1361,1),(1364,1)] := by decide
  rw [he] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact gsub1
  · exact gsub2
  · exact gsub3
  · exact gsub4
  · exact gsub5
  · exact gsub6
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem prefix_gate12 (a b:Fin 5) (h:prefixGate 12 6 a.val b.val=true):
    pavoidSubtree (9-a.val-b.val) 6 (preCols 12 a.val b.val) (removeSingles (lowData data12 (6+1-(9-a.val-b.val)))) := by
  fin_cases a <;> fin_cases b
  · exact (by decide : prefixGate 12 6 0 0 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 0 1 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 0 2 ≠ true) h |>.elim
  · exact gsub0
  · exact (by decide : prefixGate 12 6 0 4 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 1 0 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 1 1 ≠ true) h |>.elim
  · exact gsub7
  · exact gsub115
  · exact (by decide : prefixGate 12 6 1 4 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 2 0 ≠ true) h |>.elim
  · exact gsub116
  · exact gsub207
  · exact gsub232
  · exact (by decide : prefixGate 12 6 2 4 ≠ true) h |>.elim
  · exact gsub233
  · exact gsub240
  · exact gsub241
  · exact gsub242
  · exact (by decide : prefixGate 12 6 3 4 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 4 0 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 4 1 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 4 2 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 4 3 ≠ true) h |>.elim
  · exact (by decide : prefixGate 12 6 4 4 ≠ true) h |>.elim
end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle
open NineStarMatching
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual_cycle_map (k:Nat) (hk:8≤k) (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin k ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i:Fin k,C.Adj (x i) (x ⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩))
    (hchord:∀ i j:Fin k,C.Adj (x i) (x j)→ (i.val+1)%k=j.val ∨ (j.val+1)%k=i.val)
    (cover:∀ m:List Nat,m.length=9→
      (∀ a∈m,maskOK k a=true)→m.Pairwise (before k)→
      (∀ i<k,cnt m i=4)→distinctRows k m=true→∃ q:Fin 11→Fin (9+k),Function.Injective q ∧ ∀ i j:Fin 11,edge k m (q i) (q j)=true→FiveCore.mask i j=true) :
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  let l:=S.toList.mergeSort (fun a b=>decide (before k (code C x a) (code C x b)))
  let m:=l.map (code C x)
  have hp:l.Perm S.toList:=List.mergeSort_perm _ _
  have hl:l.length=9:=hp.length_eq.trans (by simp [hS])
  have hn:l.Nodup:=hp.nodup_iff.mpr S.nodup_toList
  have hs (u:Fin 21):u∈l ↔ u∈S:=hp.mem_iff.trans Finset.mem_toList
  have hm9:m.length=9:=by simp [m,hl]
  have horder:m.Pairwise (before k):=by
    apply List.pairwise_map.mpr
    apply (List.pairwise_mergeSort
      (le:=fun a b:Fin 21=>decide (before k (code C x a) (code C x b)))
      (fun a b c h1 h2=>decide_eq_true (before_trans k _ _ _ (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b=>by rcases before_total k (code C x a) (code C x b) with h|h <;> simp [h]) _).imp
    exact fun h=>of_decide_eq_true h
  have hmask:∀ a∈m,maskOK k a=true := by
    intro a ha
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
    have hbit (i:Nat) (hi:i<k) :
        ¬((code C x u).testBit i=true ∧ (code C x u).testBit ((i+1)%k)=true) := by
      intro h
      let j:Fin k:=⟨i,hi⟩
      let j':Fin k:=⟨(i+1)%k,Nat.mod_lt _ (by omega)⟩
      have h1:(code C x u).testBit j.val=decide (C.Adj (x j) u):=code_bit C x u j
      have h2:(code C x u).testBit j'.val=decide (C.Adj (x j') u):=code_bit C x u j'
      have ha:C.Adj (x j) u:=of_decide_eq_true (h1.symm.trans h.1)
      have hb:C.Adj (x j') u:=of_decide_eq_true (h2.symm.trans h.2)
      exact (C.isIndepSet_neighborSet_of_triangleFree ht u) ha.symm hb.symm (hedge j).ne (hedge j)
    unfold maskOK
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨code_bound C x u,weight_cap k _ (by omega) hbit⟩,?_⟩
    apply List.all_eq_true.mpr
    intro i hi
    have hh:=hbit i (List.mem_range.mp hi)
    cases ha:(code C x u).testBit i <;> cases hb:(code C x u).testBit ((i+1)%k) <;> simp_all
  have hcnt:∀ i<k,cnt m i=4:=by
    intro i hi
    let j:Fin k:=⟨i,hi⟩
    unfold cnt
    rw [show m=l.map (code C x) from rfl,List.filter_map,List.length_map]
    change (l.filter (fun u=>(code C x u).testBit i)).length=4
    rw [show (fun u=>(code C x u).testBit i)=(fun u=>decide (C.Adj (x j) u)) from funext (fun u=>code_bit C x u j),
      (hp.filter _).length_eq,TwoAttachment.list_card]
    exact hc j
  have hd:distinctRows k m=true:=by
    unfold distinctRows
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases h:i=j
    · simp [h]
    · simp only [h,decide_false,Bool.false_or]
      by_contra hh
      have hfalse:m.any (fun a=>a.testBit i != a.testBit j)=false:=Bool.eq_false_iff.mpr hh
      let a:Fin k:=⟨i,List.mem_range.mp hi⟩
      let b:Fin k:=⟨j,List.mem_range.mp hj⟩
      have hab:a≠b:=fun he=>h (congrArg Fin.val he)
      apply distinct_small_attachments C S hg ht (x a) (x b) (hx a) (hx b) (x.injective.ne hab) (hc a)
      ext u
      have hdif (hu:u∈S): C.Adj (x a) u ↔ C.Adj (x b) u := by
        have hum:code C x u∈m:=List.mem_map.mpr ⟨u,(hs u).mpr hu,rfl⟩
        have he:(code C x u).testBit i=(code C x u).testBit j:=by
          by_contra hne
          have h':m.any (fun a=>a.testBit i != a.testBit j)=true:=
            List.any_eq_true.mpr ⟨code C x u,hum,by simpa using hne⟩
          rw [hfalse] at h'
          contradiction
        change (code C x u).testBit a.val=(code C x u).testBit b.val at he
        rw [code_bit,code_bit] at he
        by_cases ha:C.Adj (x a) u <;> by_cases hb:C.Adj (x b) u <;> simp_all
      simp only [mem_filter]
      exact ⟨fun ⟨hu,ha⟩=>⟨hu,(hdif hu).mp ha⟩,fun ⟨hu,hb⟩=>⟨hu,(hdif hu).mpr hb⟩⟩
  obtain ⟨q,hqi,hqe⟩:=cover m hm9 hmask horder hcnt hd
  let gFun (i:Fin (9+k)):Fin 21 :=
    if h:i.val<9 then l[i.val]'(by omega) else x ⟨i.val-9,by omega⟩
  have gS (i:Fin (9+k)) (hi:i.val<9):gFun i∈S:=by
    simp only [gFun,dif_pos hi]
    exact (hs _).mp (List.getElem_mem _)
  have gN (i:Fin (9+k)) (hi:¬i.val<9):gFun i∉S:=by
    simp only [gFun,dif_neg hi]
    exact hx _
  have gi:Function.Injective gFun:=by
    intro i j he
    by_cases hi:i.val<9 <;> by_cases hj:j.val<9
    · simp only [gFun,dif_pos hi,dif_pos hj] at he
      exact Fin.ext (hn.getElem_inj_iff.mp he)
    · exact (gN j hj (he ▸ gS i hi)).elim
    · exact (gN i hi (he.symm ▸ gS j hj)).elim
    · simp only [gFun,dif_neg hi,dif_neg hj] at he
      have h:=congrArg Fin.val (x.injective he)
      apply Fin.ext
      change i.val-9=j.val-9 at h
      omega
  let g:Fin (9+k) ↪ Fin 21:=⟨gFun,gi⟩
  apply SixCycle.lift_mask C g (edge k m) q hqi hqe
  have symm (i j:Fin (9+k)):edge k m i j=edge k m j i:=by
    by_cases h:i=j
    · subst j;rfl
    · unfold edge;rw [min_comm,max_comm];simp [h,Ne.symm]
  suffices hh:∀ i j:Fin (9+k), i<j→C.Adj (g i) (g j)→edge k m i j=true by
    intro i j h
    rcases lt_trichotomy i j with hh0|rfl|hh0
    · exact hh i j hh0 h
    · exact (h.ne rfl).elim
    · rw [symm];exact hh j i hh0 h.symm
  intro i j hij hadj
  have hv:i.val<j.val:=hij
  simp only [edge,if_neg (ne_of_lt hij),min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
  by_cases hj:j.val<9
  · exact (hI (gS i (by omega)) (gS j hj) hadj.ne hadj).elim
  rw [if_neg hj]
  by_cases hi:i.val<9
  · rw [if_pos hi]
    have hiM:i.val < m.length:=by omega
    have hiL:i.val < l.length:=by omega
    rw [getElem!_pos m i.val hiM]
    have hml : m[i.val]'(hiM)=code C x (l[i.val]'(hiL)) := by simp [m]
    rw [hml]
    let j':Fin k:=⟨j.val-9,by omega⟩
    change (code C x l[i.val]).testBit j'.val=true
    rw [code_bit]
    apply decide_eq_true
    change C.Adj (gFun i) (gFun j) at hadj
    simp only [gFun,dif_pos hi,dif_neg hj] at hadj
    exact hadj.symm
  rw [if_neg hi]
  let a:Fin k:=⟨i.val-9,by omega⟩
  let b:Fin k:=⟨j.val-9,by omega⟩
  change C.Adj (gFun i) (gFun j) at hadj
  simp only [gFun,dif_neg hi,dif_neg hj] at hadj
  have h:=hchord a b hadj
  have ha:a.val=i.val-9:=rfl
  have hb:b.val=j.val-9:=rfl
  have ha1:a.val+1<k:=by omega
  simp only [Nat.mod_eq_of_lt ha1] at h
  rcases h with h|h
  · have he:j.val-i.val=1:=by omega
    simp [he]
  · have hbb:b.val+1=k:=by
      by_contra ht
      have hlt:b.val+1<k:=by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    rw [hbb,Nat.mod_self] at h
    have he:j.val-i.val=k-1:=by omega
    simp [he]

end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEightCycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem zero_cost_even_gate12 (k d:Nat) (hk12:k=12) (hd:d=9*(k/2)-4*k)
    (data:List (Nat×Nat)) (hdata:data=dataExpected k d)
    (hA:cost k (alternating k 0)=0) (hB:cost k (alternating k 1)=0)
    (hAB:alternating k 0<alternating k 1)
    (ha0:(alternating k 0).testBit 0=true) (hb1:(alternating k 1).testBit 1=true)
    (hk:2≤k)
    (hzero:∀ z,maskOK k z=true→cost k z=0→z=alternating k 0∨z=alternating k 1)
    (hall:∀ (a b:Fin 5),prefixGate k d a.val b.val=true→
      ∀ l∈genPAvoid (removeSingles (lowData data (d+1-(9-a.val-b.val)))) (9-a.val-b.val) d (preCols k a.val b.val) (rowState 12 (preCols k a.val b.val)),False)
    (m:List Nat) (hm9:m.length=9)
    (hm:∀ z∈m,maskOK k z=true) (hs:m.Pairwise (before k))
    (hr:∀ i<k,cnt m i=4) (hdis:distinctRows k m=true):
    gate12 m=true := by
  subst k
  by_contra hno
  have hng:gate12 m=false:=Bool.eq_false_iff.mpr hno
  have hw:∀ z∈m,weight 12 z≤12/2:=by
    intro z hz
    have hh:=hm z hz
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.2
  have hsum:d=(m.map (cost 12)).sum:=hd.trans (total_cost 12 m hm9 hw hr).symm
  obtain ⟨a,b,l,he,hl⟩:=split_even 12 _ _ m hA hB hAB (fun z hz h=>hzero z (hm z hz) h) hs
  let p:=preCols 12 a b
  have hep:m=p++l:=he
  have hlen:p.length=a+b:=by simp [p,preCols]
  have hlenl:l.length=9-a-b:=by
    rw [hep,List.length_append,hlen] at hm9
    omega
  have hab:a+b≤9:=by rw [hep,List.length_append,hlen] at hm9;omega
  have hca:cnt (List.replicate a (alternating 12 0)) 0=a:=by unfold cnt; rw [List.filter_replicate]; simp [ha0]
  have hcb:cnt (List.replicate b (alternating 12 1)) 1=b:=by unfold cnt; rw [List.filter_replicate]; simp [hb1]
  have ha:a≤4:=by
    have hh:=hr 0 (by omega)
    rw [he,count_append,count_append,hca] at hh
    omega
  have hb:b≤4:=by
    have hh:=hr 1 (by omega)
    rw [he,count_append,count_append,hcb] at hh
    omega
  have hsuml:d=(l.map (cost 12)).sum:=by
    rw [he,List.map_append,List.map_append,List.sum_append,List.sum_append] at hsum
    simp [List.map_replicate,hA,hB] at hsum
    exact hsum
  have hl1:∀ z∈l,1≤cost 12 z:=fun z hz=>hl z hz
  have hnd:=low_sum_bound 12 l hl1
  have hrows:∀ i<12,cnt (p++l) i=4:=hep ▸ hr
  have hdist:distinctRows 12 (p++l)=true:=hep ▸ hdis
  have hfit:=fastFit_completion 12 p l hrows
  have hcompat:=fastCompat_completion 12 p l hrows hdist
  have hgate:prefixGate 12 d a b=true:=by
    unfold prefixGate
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨hab,by omega⟩,?_⟩,?_⟩ <;> rw [←hlenl]
    · exact hfit
    · exact hcompat
  have hmdata:∀ z∈l,(z,cost 12 z)∈lowData data (d+1-(9-a-b)):=by
    intro z hz
    apply List.mem_filter.mpr
    have hh:=hm z (hep ▸ List.mem_append_right p hz)
    have hhh:=hh
    simp only [maskOK,Bool.and_eq_true,decide_eq_true_eq] at hhh
    have hbound:=low_single_bound 12 l z hl1 hz
    have hcost:cost 12 z≤d+1-(9-a-b):=by omega
    refine ⟨?_,decide_eq_true ⟨hl1 z hz,hcost⟩⟩
    rw [hdata,dataExpected]
    apply List.mem_map.mpr
    exact ⟨z,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hhh.1.1,hh⟩,decide_eq_true (by omega)⟩,rfl⟩
  have hsl:l.Pairwise (before 12):= (List.pairwise_append.mp (hep ▸ hs)).2.1
  have hms:∀ z∈l,(z,cost 12 z)∈removeSingles (lowData data (d+1-(9-a-b))):=by
    intro z hz
    apply List.mem_filter.mpr
    refine ⟨hmdata z hz,?_⟩
    change (!(oneBlock z))=true
    rw [one_false m z (hep ▸ List.mem_append_right p hz) hng]
    rfl
  have hgen:=genPAvoid_complete _ l p d hms hsl hsuml hrows hdist (hep ▸ hng)
  have hlisted:=hall ⟨a,by omega⟩ ⟨b,by omega⟩ hgate
  rw [hlenl] at hgen
  exact hlisted (p++l) hgen

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem zero12 : ∀ z,maskOK 12 z=true→cost 12 z=0→z=alternating 12 0∨z=alternating 12 1 :=
  zero_from_data 12 6 data12 data_eq12 (by decide)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem cover12 : ∀ m:List Nat,m.length=9→
      (∀ a∈m,maskOK 12 a=true)→m.Pairwise (before 12)→
      (∀ i<12,cnt m i=4)→distinctRows 12 m=true→∃ q:Fin 11→Fin 21,Function.Injective q ∧ ∀ i j:Fin 11,edge 12 m (q i) (q j)=true→FiveCore.mask i j=true := by
  intro m hm hmask hs hr hd
  apply gate12_good m hm
  exact zero_cost_even_gate12 12 6 rfl rfl data12 data_eq12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) zero12 prefix_gate12 m hm hmask hs hr hd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem actual12 (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (x:Fin 12 ↪ Fin 21) (hx:∀ i,x i∉S)
    (hc:∀ i,(S.filter (C.Adj (x i))).card=4)
    (hedge:∀ i,C.Adj (x i) (x (i+1)))
    (hchord:∀ i j:Fin 12,C.Adj (x i) (x j)→(i.val+1)%12=j.val ∨ (j.val+1)%12=i.val) :
    TwoAttachment.target ⊑ Cᶜ :=
  actual_cycle_map 12 (by decide) C ht S hS hI hg x hx hc hedge hchord cover12

end BEightCycle
open Finset SimpleGraph
open scoped Classical
namespace BEight
open NineStarMatching

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem at_least_eight (C:SimpleGraph (Fin 21)) (ht:C.CliqueFree 3)
    (hα:∀ S:Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21))→S.card≤9)
    (S:Finset (Fin 21)) (hS:S.card=9) (hI:C.IsIndepSet (S : Set (Fin 21)))
    (hg:∀ a b:Fin 21,a∉S→b∉S→a≠b→¬TwoAttachment.graphGate C S a b)
    (hnc:∀ x:Fin 6 ↪ Fin 21,(∀ i,x i∉S)→¬(∀ i,C.Adj (x i) (x (i+1))))
    (hB:8≤(((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card):
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  let T:=(univ : Finset (Fin 21))\S
  have hT:T.card=12:=by simp [T,card_sdiff_of_subset (subset_univ _),hS]
  by_cases hno:BEightForest.NoCycle C T
  · exact BEightForest.actual_forest C T hT hno hB
  obtain ⟨k,hk,hkT,x,hx,he,hchord⟩:=BEightForest.shortest_of_not_nocycle C T hno
  have hbr:=BEightForest.cycle_branch C T k hk x hx he
  have hxn (i:Fin k):x i∉S:=(mem_sdiff.mp (hx i)).2
  have hc (i:Fin k):(S.filter (C.Adj (x i))).card=4:=
    all_branch_four C ht S hS hg (by omega) (x i) (mem_filter.mpr ⟨hx i,hbr i⟩)
  have hk12:k≤12:=hkT.trans hT.le
  interval_cases k
  · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (x 0)) (he 0)
      (he 2).symm (x.injective.ne (by decide)) (he 1)).elim
  · exact (FourBranchStructure.no_branch_square C ht hα S hS hI hg
      (x 0) (x 1) (x 2) (x 3) (hxn 0) (hxn 1) (hxn 2) (hxn 3)
      (x.injective.ne (by decide)) (x.injective.ne (by decide))
      (hbr 0) (hbr 1) (hbr 2) (hbr 3) (he 0) (he 1) (he 2) (he 3)).elim
  · apply False.elim
    apply FiveCore.no_branch_cycle5 C ht hα S hS hI hg x (fun i=>⟨hxn i,hbr i⟩)
    intro i j hj
    simp only [FiveCore.cyc,Bool.or_eq_true,beq_iff_eq] at hj
    rcases hj with h|h
    · have h' : i+1=j := Fin.ext h
      rw [←h'];exact he i
    · have h' : j+1=i := Fin.ext h
      rw [←h'];exact (he j).symm
  · apply False.elim
    exact hnc x hxn (fun i=>he i)
  · exact (no_seven C ht S hS x hc (fun i=>he i)).elim
  · exact BEightCycle.actual8 C ht S hS hI hg x hxn hc (fun i=>he i) hchord
  · exact BEightCycle.actual9 C ht S hS hI hg x hxn hc (fun i=>he i) hchord
  · exact BEightCycle.actual10 C ht S hS hI hg x hxn hc (fun i=>he i) hchord
  · exact BEightCycle.actual11 C ht S hS hI hg x hxn hc (fun i=>he i) hchord
  · exact BEightCycle.actual12 C ht S hS hI hg x hxn hc (fun i=>he i) hchord

end BEight
end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro C ht hd ha he hdeg hgate hnc hmin
  obtain ⟨S,hS,hI⟩:=he
  have hall : NineStarMatching.allNoGate C := by
    intro S' hS' hi a b ha hb hab hg
    apply hgate S' a b hS' hi ha hb hab
    unfold TwoAttachment.graphGate TwoAttachment.gate at hg
    simpa only [decide_eq_false_iff_not] using hg
  have hEq : let T := (univ : Finset (Fin 21))\S
      T.filter (NineStarMatching.branch C T) = T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
    dsimp
    rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.branch_count_eq]
    ext v
    simp [NineStarMatching.branch]
  apply BEight.at_least_eight C ht ha S hS hI (hall S hS hI) (hnc S hS hI)
  rw [hEq]
  exact hmin S hS hI
