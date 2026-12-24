import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-! The attachment gate rules out a four-cycle or five-cycle among
five exterior branching vertices. Thus the ten forest cores suffice.
Private leaf lists and consecutive pairs normalize the other seven
vertices. Every one of 579 eligible labeled leaf allocations carries
a kernel-checked embedding certificate. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1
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
/- A finite graph of maximum degree one can be listed in consecutive pairs,
with its isolated vertices following the pairs. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem pair_order (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (hm : ∀ x y z, x∈T → y∈T → z∈T → C.Adj x y → C.Adj x z → y=z) :
    ∃ l : List (Fin 21), l.Nodup ∧ l.toFinset=T ∧
      ∀ i j : Nat, (hi : i<l.length) → (hj : j<l.length) →
        C.Adj l[i] l[j] → i/2=j/2 := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hE : ∃ x∈T, ∃ y∈T, C.Adj x y
    · obtain ⟨x,hx,y,hy,hxy⟩ := hE
      let U := (T.erase x).erase y
      have hus : U⊂T := by
        apply Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      have hu : U⊆T := hus.subset
      obtain ⟨l,hn,hl,hord⟩ := ih U hus (fun a b c ha hb hc hab hac =>
        hm a b c (hu ha) (hu hb) (hu hc) hab hac)
      have hxn : x∉l := by
        intro h
        have h' : x∈U := hl ▸ List.mem_toFinset.mpr h
        simp [U] at h'
      have hyn : y∉l := by
        intro h
        have h' : y∈U := hl ▸ List.mem_toFinset.mpr h
        simp [U] at h'
      refine ⟨x::y::l, by simp [hxn,hyn,hxy.ne,hn], ?_,?_⟩
      · rw [List.toFinset_cons,List.toFinset_cons,hl]
        ext a
        simp only [mem_insert,U,mem_erase]
        by_cases hax : a=x <;> by_cases hay : a=y <;> simp_all
      · intro i j hi hj hAdj
        have hlen : (x::y::l).length=l.length+2 := by simp
        have hmember (i : Nat) (hi : i<l.length) : l[i]∈U := by
          rw [←hl]
          simp
        have hnotx (i : Nat) (hi : i<l.length) : l[i]≠x := by
          have hh := hmember i hi
          simp [U] at hh
          exact hh.2.1
        have hnoty (i : Nat) (hi : i<l.length) : l[i]≠y := by
          have hh := hmember i hi
          simp [U] at hh
          exact hh.1
        have splitNat (n : Nat) : n=0 ∨ n=1 ∨ ∃ k, n=k+2 := by
          by_cases h : n<2
          · omega
          · exact Or.inr (Or.inr ⟨n-2,by omega⟩)
        obtain rfl | rfl | ⟨i,rfl⟩ := splitNat i
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · rfl
          · decide
          · have hj' : j<l.length := by omega
            have hh : C.Adj x l[j] := by simpa using hAdj
            exact (hnoty j hj' (hm x y l[j] hx hy (hu (hmember j hj')) hxy hh).symm).elim
        · obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · decide
          · rfl
          · have hj' : j<l.length := by omega
            have hh : C.Adj y l[j] := by simpa using hAdj
            exact (hnotx j hj' (hm y x l[j] hy hx (hu (hmember j hj')) hxy.symm hh).symm).elim
        · have hi' : i<l.length := by omega
          obtain rfl | rfl | ⟨j,rfl⟩ := splitNat j
          · have hh : C.Adj x l[i] := by simpa using hAdj.symm
            exact (hnoty i hi' (hm x y l[i] hx hy (hu (hmember i hi')) hxy hh).symm).elim
          · have hh : C.Adj y l[i] := by simpa using hAdj.symm
            exact (hnotx i hi' (hm y x l[i] hy hx (hu (hmember i hi')) hxy.symm hh).symm).elim
          · have hj' : j<l.length := by omega
            have hh : C.Adj l[i] l[j] := by simpa using hAdj
            have he := hord i j hi' hj' hh
            omega
    · refine ⟨T.toList,T.nodup_toList,by simp,?_⟩
      intro i j hi hj ha
      exact (hE ⟨_,Finset.mem_toList.mp (List.getElem_mem hi),_,Finset.mem_toList.mp (List.getElem_mem hj),ha⟩).elim

end ExteriorMatchingSimple
namespace NineStarMatching
def branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a : Fin 21) : Prop :=
    ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem no_branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
    (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
  by_contra h
  exact hn ⟨b,hb,c,hc,h,hab,hac⟩

end NineStarMatching
namespace NineStarMatching

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem large_attachment_not_branch (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=9)
    (hgate : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬ TwoAttachment.graphGate C S a b)
    (x : Fin 21) (hx : x∉S) (hxa : 5 ≤ (S.filter (C.Adj x)).card) :
    ¬ branch C ((univ : Finset (Fin 21)) \ S) x := by
  classical
  rintro ⟨y,hy,z,hz,hyz,hxy,hxz⟩
  have hyn : y∉S := (mem_sdiff.mp hy).2
  have hzn : z∉S := (mem_sdiff.mp hz).2
  have hnyz : ¬C.Adj y z := (C.isIndepSet_neighborSet_of_triangleFree ht x) hxy hxz hyz
  let A := S.filter (C.Adj x)
  let B := S.filter (C.Adj y)
  let D := S.filter (C.Adj z)
  have hsub (v : Fin 21) (hv : C.Adj x v) : S.filter (C.Adj v)⊆S\A := by
    intro u hu
    obtain ⟨huS,hvu⟩:=mem_filter.mp hu
    apply mem_sdiff.mpr
    refine ⟨huS,?_⟩
    intro huA
    exact (C.isIndepSet_neighborSet_of_triangleFree ht u) (mem_filter.mp huA).2.symm hvu.symm hv.ne hv
  have hc : (S\A).card ≤4 := by
    rw [card_sdiff_of_subset (filter_subset _ _),hS]
    omega
  have hBD : (B∪D).card≤4 := (card_le_card (union_subset (hsub y hxy) (hsub z hxz))).trans hc
  have hB : B.card≤4 := (card_le_card (subset_union_left : B⊆B∪D)).trans hBD
  have hD : D.card≤4 := (card_le_card (subset_union_right : D⊆B∪D)).trans hBD
  have hsum := card_union_add_card_inter B D
  have hIle : (B∩D).card≤B.card := card_le_card inter_subset_left
  have hI : S.filter (fun u=>C.Adj y u ∧ C.Adj z u)=B∩D := by ext u; simp [B,D]; tauto
  apply hgate y z hyn hzn hyz
  unfold TwoAttachment.graphGate TwoAttachment.gate
  rw [hI]
  change (B.card≤3 ∧ D.card≤3) ∨ (decide (C.Adj y z)=false ∧ _) 
  simp only [decide_eq_false_iff_not.mpr hnyz,true_and]
  change (B.card≤3 ∧ D.card≤3) ∨ ((B.card≤2 ∧ D.card≤4) ∨ (D.card≤2 ∧ B.card≤4) ∨
    (B.card=3 ∧ D.card=4 ∧ 1≤(B∩D).card) ∨ (B.card=4 ∧ D.card=3 ∧ 1≤(B∩D).card) ∨
    (B.card=4 ∧ D.card=4 ∧ (B∩D).card=4))
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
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
namespace NineStarMatching

/- The no-gate premise on every independent nine-set. -/
def allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
  ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
    ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b

/- A sufficient low-low gate does not need the adjacency bit. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem not_two_low (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (a b : Fin 21) (ha : a∉S) (hb : b∉S) (hne : a≠b)
    (hlo : (S.filter (C.Adj a)).card≤3) : 4≤(S.filter (C.Adj b)).card := by
  by_contra h
  exact hg a b ha hb hne (Or.inl ⟨hlo,by omega⟩)

/- A low attachment of at most two, on a nonedge, excludes a second attachment at most four. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem adj_attach_disjoint (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b) :
    Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (C.isIndepSet_neighborSet_of_triangleFree ht u)
    (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hab.ne hab

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem nonempty_attachment (C : SimpleGraph (Fin 21))
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hi : C.IsIndepSet (S : Set (Fin 21)))
    (a : Fin 21) (ha : a∉S) : 1≤(S.filter (C.Adj a)).card := by
  by_contra h
  have he : (S.filter (C.Adj a)).card=0 := by omega
  have hnone (b : Fin 21) (hb : b∈S) : ¬C.Adj a b := by
    intro hab
    have hpos : 0<(S.filter (C.Adj a)).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hab⟩⟩
    omega
  have hind : C.IsIndepSet ((insert a S : Finset (Fin 21)) : Set (Fin 21)) := by
    intro b hb c hc hne had
    simp only [Finset.mem_coe,mem_insert] at hb hc
    rcases hb with rfl|hb <;> rcases hc with rfl|hc
    · exact hne rfl
    · exact hnone _ hc had
    · exact hnone _ hb had.symm
    · exact hi hb hc hne had
  have hbound := hα _ hind
  rw [card_insert_of_notMem ha,hS] at hbound
  omega

/- Under the old pair-gate exclusion, three branching centres forming a path
force the two end attachments to have size four. -/
end NineStarMatching
open Finset SimpleGraph
open scoped Classical
namespace FourBranchStructure
open NineStarMatching

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem pair_attachment_union_five (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x y : Fin 21) (hx : x∉S) (hy : y∉S) (hxy : x≠y)
    (hbx : branch C ((univ : Finset (Fin 21))\S) x)
    (hby : branch C ((univ : Finset (Fin 21))\S) y) :
    5≤(S.filter (C.Adj x)∪S.filter (C.Adj y)).card := by
  classical
  let A := S.filter (C.Adj x)
  let B := S.filter (C.Adj y)
  have ha : A.card≤4 := by
    by_contra hh
    exact large_attachment_not_branch C ht S hS hg x hx (by change 5≤A.card; omega) hbx
  have hb : B.card≤4 := by
    by_contra hh
    exact large_attachment_not_branch C ht S hS hg y hy (by change 5≤B.card; omega) hby
  have ha1 : 1≤A.card := nonempty_attachment C hα S hS hI x hx
  have hb1 : 1≤B.card := nonempty_attachment C hα S hS hI y hy
  have hIeq : S.filter (fun u=>C.Adj x u ∧ C.Adj y u)=A∩B := by ext u; simp [A,B]; tauto
  have hsum:=card_union_add_card_inter A B
  have hunA:=card_le_card (subset_union_left : A⊆A∪B)
  have hunB:=card_le_card (subset_union_right : B⊆A∪B)
  change 5≤(A∪B).card
  by_contra hh
  apply hg x y hx hy hxy
  unfold TwoAttachment.graphGate TwoAttachment.gate
  rw [hIeq]
  change (A.card≤3 ∧ B.card≤3) ∨ (decide (C.Adj x y)=false ∧ _)
  by_cases hadj : C.Adj x y
  · have hds := adj_attach_disjoint C ht S x y hadj
    change Disjoint A B at hds
    rw [card_union_of_disjoint hds] at hh
    exact Or.inl ⟨by omega,by omega⟩
  · simp only [decide_eq_false_iff_not.mpr hadj,true_and]
    change (A.card≤3 ∧ B.card≤3) ∨ ((A.card≤2 ∧ B.card≤4) ∨ (B.card≤2 ∧ A.card≤4) ∨
      (A.card=3 ∧ B.card=4 ∧ 1≤(A∩B).card) ∨ (A.card=4 ∧ B.card=3 ∧ 1≤(A∩B).card) ∨
      (A.card=4 ∧ B.card=4 ∧ (A∩B).card=4))
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem no_branch_square (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hw : w∉S)
    (hxz : x≠z) (hyw : y≠w)
    (hbx : branch C ((univ : Finset (Fin 21))\S) x)
    (hby : branch C ((univ : Finset (Fin 21))\S) y)
    (hbz : branch C ((univ : Finset (Fin 21))\S) z)
    (hbw : branch C ((univ : Finset (Fin 21))\S) w)
    (hxy : C.Adj x y) (hyz : C.Adj y z) (hzw : C.Adj z w) (hwx : C.Adj w x) : False := by
  classical
  let A := S.filter (C.Adj x)∪S.filter (C.Adj z)
  let B := S.filter (C.Adj y)∪S.filter (C.Adj w)
  have hA : 5≤A.card := pair_attachment_union_five C ht hα S hS hI hg x z hx hz hxz hbx hbz
  have hB : 5≤B.card := pair_attachment_union_five C ht hα S hS hI hg y w hy hw hyw hby hbw
  have hdis : Disjoint A B := by
    apply Finset.disjoint_union_left.mpr
    refine ⟨Finset.disjoint_union_right.mpr ⟨adj_attach_disjoint C ht S x y hxy,
      adj_attach_disjoint C ht S x w hwx.symm⟩,Finset.disjoint_union_right.mpr ⟨
      adj_attach_disjoint C ht S z y hyz.symm,adj_attach_disjoint C ht S z w hzw⟩⟩
  have hsub : A∪B⊆S := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (union_subset (filter_subset _ _) (filter_subset _ _))
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis,hS] at h
  omega

end FourBranchStructure
open Finset SimpleGraph
open scoped Classical
namespace FiveCore
open NineStarMatching
def cyc (i j : Fin 5) : Bool := (i.val+1)%5==j.val || (j.val+1)%5==i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem cycle_bound (A : Fin 5 → Finset (Fin 21)) (S : Finset (Fin 21))
    (hs : S.card=9) (hsub : ∀ i, A i⊆S)
    (hd : ∀ i j, cyc i j=true → Disjoint (A i) (A j))
    (hlo : ∀ i, 3≤(A i).card)
    (hp : ∀ i j, i≠j → 4≤(A i).card ∨ 4≤(A j).card) : False := by
  classical
  have hcount (s : Fin 21) : (univ.filter (fun i : Fin 5 => s∈A i)).card≤2 := by
    have hh : ∀ p : Fin 5→Bool, (∀ i j, cyc i j=true → ¬(p i=true ∧ p j=true)) →
        (univ.filter (fun i : Fin 5=>p i=true)).card≤2 := by decide
    simpa only [decide_eq_true_eq] using hh (fun i=>decide (s∈A i)) (by
      intro i j hij h
      exact Finset.disjoint_left.mp (hd i j hij) (of_decide_eq_true h.1) (of_decide_eq_true h.2))
  have hsum : ∑ i : Fin 5, (A i).card ≤ 18 := by
    have heq : ∑ i : Fin 5, (A i).card = ∑ s∈S, (univ.filter (fun i : Fin 5 => s∈A i)).card := by
      calc
        _ = ∑ i : Fin 5, ∑ s∈S, if s∈A i then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          rw [←sum_filter]
          have he : S.filter (fun s=>s∈A i)=A i := by ext s; simp; exact fun hm => hsub i hm
          simp [he]
        _ = _ := by rw [sum_comm]; simp [←sum_filter]
    rw [heq]
    exact (sum_le_sum fun s _=>hcount s).trans (by simp [hs])
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsum
  have h01 := hp 0 1 (by decide)
  have h02 := hp 0 2 (by decide)
  have h03 := hp 0 3 (by decide)
  have h04 := hp 0 4 (by decide)
  have h12 := hp 1 2 (by decide)
  have h13 := hp 1 3 (by decide)
  have h14 := hp 1 4 (by decide)
  have h23 := hp 2 3 (by decide)
  have h24 := hp 2 4 (by decide)
  have h34 := hp 3 4 (by decide)
  have h0 := hlo 0; have h1 := hlo 1; have h2 := hlo 2; have h3 := hlo 3; have h4 := hlo 4
  change (A 0).card+((A 1).card+((A 2).card+((A 3).card+(A 4).card)))≤18 at hsum
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem no_branch_cycle5 (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x : Fin 5 ↪ Fin 21)
    (hx : ∀ i, x i∉S ∧ branch C ((univ : Finset (Fin 21))\S) (x i))
    (hc : ∀ i j, cyc i j=true → C.Adj (x i) (x j)) : False := by
  classical
  let A := fun i : Fin 5=>S.filter (C.Adj (x i))
  have hhi (i : Fin 5) : (A i).card≤4 := by
    by_contra hh
    exact large_attachment_not_branch C ht S hS hg (x i) (hx i).1 (by change 5≤(A i).card; omega) (hx i).2
  have hp (i j : Fin 5) (hne : i≠j) : 4≤(A i).card ∨ 4≤(A j).card := by
    by_contra hh
    apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hne)
    unfold TwoAttachment.graphGate TwoAttachment.gate
    exact Or.inl ⟨by change (A i).card≤3; omega,by change (A j).card≤3; omega⟩
  have hlo (i : Fin 5) : 3≤(A i).card := by
    by_contra hh
    let j := i+2
    have hij : i≠j := by fin_cases i <;> decide
    have hnj : ¬ C.Adj (x i) (x j) := by
      intro hij'
      let k := i+1
      have hki : cyc k i=true := by fin_cases i <;> decide
      have hkj : cyc k j=true := by fin_cases i <;> decide
      exact (C.isIndepSet_neighborSet_of_triangleFree ht (x k))
        (hc k i hki) (hc k j hkj) (x.injective.ne hij) hij'
    apply hg (x i) (x j) (hx i).1 (hx j).1 (x.injective.ne hij)
    unfold TwoAttachment.graphGate TwoAttachment.gate
    refine Or.inr ⟨?_,Or.inl ⟨?_,hhi j⟩⟩
    · simp [hnj]
    · change (A i).card≤2; omega
  exact cycle_bound A S hS (fun i=>filter_subset _ _) (fun i j h=>adj_attach_disjoint C ht S _ _ (hc i j h)) hlo hp
end FiveCore
open Finset SimpleGraph
open scoped Classical
namespace FiveCore
open NineStarMatching
def pairBit (i j : Fin 5) : Fin 10 :=
  Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
def code (e : Fin 10) : Nat := ![0,1,3,7,15,20,21,28,29,58] e
def core (e : Fin 10) (i j : Fin 5) : Bool :=
  if i=j then false else (code e).testBit (pairBit i j).val
def need (e : Fin 10) : Fin 5→Nat := ![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,1,1]] e
def eligible (e : Fin 10) (a b c d f : Fin 8) : Bool :=
  decide (a.val+b.val+c.val+d.val+f.val≤7) &&
  decide (need e 0≤a.val) && decide (need e 1≤b.val) && decide (need e 2≤c.val) &&
  decide (need e 3≤d.val) && decide (need e 4≤f.val)
def edge (e : Fin 10) (a b c d f : Fin 8) (i j : Fin 12) : Bool :=
  if i=j then false else
  let u := (min i j).val
  let v := (max i j).val
  if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
  else if u=0 then decide (v<5+a.val)
  else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
  else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
  else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
  else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
  else
    let s := 5+a.val+b.val+c.val+d.val+f.val
    decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)
def decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 16^i % 16)
def mask (i j : Fin 11) : Bool :=
  (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)
def good (e : Fin 10) (a b c d f : Fin 8) (n : Nat) : Prop :=
  Function.Injective (fun i : Fin 11 => decode n i.val) ∧
  ∀ i j : Fin 11, edge e a b c d f (decode n i.val) (decode n j.val)=true → mask i j=true
instance (e : Fin 10) (a b c d f : Fin 8) (n : Nat) : Decidable (good e a b c d f n) := by unfold good; infer_instance
end FiveCore
open Finset SimpleGraph
open scoped Classical
namespace FiveCore
open NineStarMatching
def rawCore (r : Fin 1024) (i j : Fin 5) : Bool :=
  if i=j then false else r.val.testBit (pairBit i j).val
def rawEncode (p : Fin 10→Bool) : Fin 1024 :=
  Fin.ofNat 1024 ((if p 0 then 1 else 0)+(if p 1 then 2 else 0)+(if p 2 then 4 else 0)+(if p 3 then 8 else 0)+(if p 4 then 16 else 0)+(if p 5 then 32 else 0)+(if p 6 then 64 else 0)+(if p 7 then 128 else 0)+(if p 8 then 256 else 0)+(if p 9 then 512 else 0))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_encode_spec (p : Fin 10→Bool) (i : Fin 10) :
    (rawEncode p).val.testBit i.val=p i := by decide +revert
def coreReorder (r : Fin 1024) : Nat :=
  (#[288896,288897,288001,288898,279937,281730,273666,288899,214529,217218,209154,231555,143746,167043,101635,288900,286993,288786,287778,288906,288901,288902,288006,288906,231557,231558,230662,288906,288903,288904,288008,288906,278929,281618,281733,281734,279602,281738,279942,281738,167045,167046,281735,281736,165254,281738,279944,281738,265490,288787,286998,288906,278934,281738,288011,288906,217111,217112,288905,288906,281737,281738,288011,288906,213521,217106,217221,217222,159877,159878,217223,217224,214082,217226,214534,217226,157190,217226,214536,217226,200978,231443,229654,288906,281623,281624,231561,288906,213526,217226,230667,288906,217225,217226,230667,288906,135570,166931,288791,288792,164246,281738,167049,281738,156182,217226,159881,217226,165259,281738,165259,281738,36115,288788,287000,288906,278936,281738,288011,288906,213528,217226,230667,288906,165259,281738,288011,288906,270753,273669,273442,273670,272434,272774,273674,273674,101637,273671,101638,273672,100742,272776,273674,273674,265378,265494,287779,288906,270758,288907,273674,288906,208935,288009,208936,288906,273673,288907,273674,288906,264370,264598,263590,281739,279603,281738,273674,281738,143415,279945,272777,281739,143416,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,265498,288906,265498,281738,273674,288906,36117,265495,200871,287001,135351,278937,273674,273674,68935,217226,205353,217226,139833,217226,273674,217226,36118,265496,200872,288906,264601,288907,273674,288906,198185,217226,230667,288906,272780,217226,273674,288906,35222,264600,265497,281739,135352,281738,273674,281738,132665,217226,273676,217226,165259,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,265498,288906,265498,281738,273674,288906,205345,209157,208930,209158,94469,209159,94470,209160,206914,207366,209162,209162,92678,207368,209162,209162,200866,200982,230435,288906,273447,230665,273448,288906,205350,231563,209162,288906,209161,231563,209162,288906,28949,200983,265383,229657,69943,281738,270761,281738,134343,213529,209162,209162,82489,281738,209162,281738,28950,200984,265384,288906,263593,281738,288011,288906,199193,231563,209162,288906,279948,281738,209162,288906,198850,199190,198182,217227,142407,214537,207369,217227,214083,217226,209162,217226,142408,217226,209162,217226,200986,200986,200986,288906,200986,200986,200986,288906,200986,217226,209162,288906,200986,217226,209162,288906,27158,199192,200985,217227,17977,281738,209164,281738,134344,217226,209162,217226,165259,281738,209162,281738,200986,200986,200986,288906,200986,281738,200986,288906,200986,217226,209162,288906,200986,281738,209162,288906,70050,287783,101411,287784,98726,101641,273674,273674,90662,94473,209162,209162,100747,100747,273674,273674,36003,286888,287780,288906,270760,288907,273674,288906,205352,231563,209162,288906,100747,288907,273674,288906,34214,36121,263592,281739,69944,281738,273674,281738,68153,281740,209162,209162,100747,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,209162,288906,265498,281738,273674,288906,26150,28953,198184,217227,10809,217228,273674,273674,68936,217226,209162,217226,100747,217226,273674,217226,200986,200986,200986,288906,200986,200986,273674,288906,200986,217226,209162,288906,200986,217226,273674,288906,35227,35227,35227,281739,35227,281738,273674,281738,35227,217226,209162,217226,165259,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,209162,288906,265498,281738,273674,288906,139825,143749,86405,143751,143410,143750,86406,143752,142402,142854,85510,142856,143754,143754,143754,143754,20885,135575,70055,288906,264375,164249,98729,288906,198855,156185,90665,288906,143754,143754,143754,288906,135346,135574,272439,165257,164915,281738,272440,281738,139830,167051,143753,167051,143754,281738,143754,281738,20886,135576,34217,288906,264376,281738,288011,288906,134681,167051,288012,288906,143754,281738,143754,288906,134338,134678,206919,157193,132662,159883,142857,159883,156739,217226,206920,217226,143754,217226,143754,217226,19990,134680,26153,288906,135577,159883,230668,288906,198856,217226,230667,288906,143754,217226,143754,288906,135578,135578,135578,135578,135578,281738,135578,281738,135578,217226,135578,217226,143754,281738,143754,281738,135578,135578,135578,288906,135578,281738,135578,288906,135578,217226,135578,288906,143754,281738,143754,288906,69938,279607,70054,100745,100403,279608,273674,273674,82486,86409,101643,101643,143754,143754,273674,273674,12710,35225,70056,288906,263480,288907,273674,288906,69161,288908,101643,288906,143754,143754,273674,288906,34995,278712,270648,281739,279604,281738,273674,281738,139832,167051,101643,281739,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,265498,288906,143754,281738,273674,288906,17974,20889,11817,159884,132664,159883,273674,273674,68040,217226,101643,217226,143754,217226,273674,217226,36123,36123,36123,288906,36123,288907,273674,288906,36123,217226,230667,288906,143754,217226,273674,288906,135578,135578,135578,135578,135578,281738,273674,281738,135578,217226,135578,217226,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,265498,288906,143754,281738,273674,288906,68930,214087,69158,92681,68150,85513,94475,94475,92227,214088,209162,209162,143754,143754,209162,209162,11814,27161,69160,288906,70057,231564,94475,288906,197960,231563,209162,288906,143754,143754,209162,288906,10806,19993,12713,167052,68152,281738,94475,281738,132552,167051,209162,209162,143754,281738,209162,281738,28955,28955,28955,288906,28955,281738,288011,288906,28955,231563,209162,288906,143754,281738,209162,288906,26819,213192,205128,217227,139720,159883,94475,217227,214084,217226,209162,217226,143754,217226,209162,217226,200986,200986,200986,288906,200986,200986,200986,288906,200986,217226,209162,288906,143754,217226,209162,288906,135578,135578,135578,135578,135578,281738,135578,281738,135578,217226,209162,217226,143754,281738,209162,281738,200986,200986,200986,288906,200986,281738,200986,288906,200986,217226,209162,288906,143754,281738,209162,288906,70058,70058,70058,70058,70058,70058,273674,273674,70058,70058,209162,209162,143754,143754,273674,273674,70058,70058,70058,288906,70058,70058,273674,288906,70058,70058,209162,288906,143754,143754,273674,288906,70058,70058,70058,70058,70058,281738,273674,281738,70058,70058,209162,209162,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,265498,209162,288906,143754,281738,273674,288906,70058,70058,70058,70058,70058,70058,273674,273674,70058,217226,209162,217226,143754,217226,273674,217226,200986,200986,200986,288906,200986,200986,273674,288906,200986,217226,209162,288906,143754,217226,273674,288906,135578,135578,135578,135578,135578,281738,273674,281738,135578,217226,209162,217226,143754,281738,273674,281738,265498,265498,265498,288906,265498,281738,273674,288906,265498,217226,209162,288906,143754,281738,273674,288906] : Array Nat)[r.val]!
def perm (r : Fin 1024) (i : Fin 5) : Fin 5 :=
  Fin.ofNat 5 (coreReorder r / 16 / 8^i.val % 8)
def kind (r : Fin 1024) : Nat := coreReorder r % 16
def rawGood (r : Fin 1024) : Prop :=
  Function.Injective (perm r) ∧
  (if kind r<10 then
    ∀ i j : Fin 5, rawCore r (perm r i) (perm r j)=core (Fin.ofNat 10 (kind r)) i j
  else if kind r=10 then
    rawCore r (perm r 0) (perm r 1)=true ∧ rawCore r (perm r 0) (perm r 2)=true ∧
    rawCore r (perm r 1) (perm r 2)=true
  else if kind r=11 then
    rawCore r (perm r 0) (perm r 1)=true ∧ rawCore r (perm r 1) (perm r 2)=true ∧
    rawCore r (perm r 2) (perm r 3)=true ∧ rawCore r (perm r 3) (perm r 0)=true
  else ∀ i j : Fin 5, cyc i j=true → rawCore r (perm r i) (perm r j)=true)
instance (r : Fin 1024) : Decidable (rawGood r) := by unfold rawGood; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_0 (i : Fin 64) : rawGood (Fin.ofNat 1024 (0*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_1 (i : Fin 64) : rawGood (Fin.ofNat 1024 (1*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_2 (i : Fin 64) : rawGood (Fin.ofNat 1024 (2*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_3 (i : Fin 64) : rawGood (Fin.ofNat 1024 (3*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_4 (i : Fin 64) : rawGood (Fin.ofNat 1024 (4*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_5 (i : Fin 64) : rawGood (Fin.ofNat 1024 (5*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_6 (i : Fin 64) : rawGood (Fin.ofNat 1024 (6*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_7 (i : Fin 64) : rawGood (Fin.ofNat 1024 (7*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_8 (i : Fin 64) : rawGood (Fin.ofNat 1024 (8*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_9 (i : Fin 64) : rawGood (Fin.ofNat 1024 (9*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_10 (i : Fin 64) : rawGood (Fin.ofNat 1024 (10*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_11 (i : Fin 64) : rawGood (Fin.ofNat 1024 (11*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_12 (i : Fin 64) : rawGood (Fin.ofNat 1024 (12*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_13 (i : Fin 64) : rawGood (Fin.ofNat 1024 (13*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_14 (i : Fin 64) : rawGood (Fin.ofNat 1024 (14*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_chunk_15 (i : Fin 64) : rawGood (Fin.ofNat 1024 (15*64+i.val)) := by decide +revert
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem checked_code (r : Fin 1024) : rawGood r := by
  let a : Fin 16 := ⟨r.val/64,by omega⟩
  let b : Fin 64 := ⟨r.val%64,by omega⟩
  have hr : r=Fin.ofNat 1024 (a.val*64+b.val) := by
    apply Fin.ext
    change r.val=(a.val*64+b.val)%1024
    simp only [a,b]
    omega
  have h (u : Fin 16) (v : Fin 64) : rawGood (Fin.ofNat 1024 (u.val*64+v.val)) := by
    fin_cases u
    · exact raw_chunk_0 v
    · exact raw_chunk_1 v
    · exact raw_chunk_2 v
    · exact raw_chunk_3 v
    · exact raw_chunk_4 v
    · exact raw_chunk_5 v
    · exact raw_chunk_6 v
    · exact raw_chunk_7 v
    · exact raw_chunk_8 v
    · exact raw_chunk_9 v
    · exact raw_chunk_10 v
    · exact raw_chunk_11 v
    · exact raw_chunk_12 v
    · exact raw_chunk_13 v
    · exact raw_chunk_14 v
    · exact raw_chunk_15 v
  rw [hr]
  exact h a b
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem raw_exists (C : SimpleGraph (Fin 21)) (x : Fin 5 ↪ Fin 21) :
    ∃ r : Fin 1024, ∀ i j : Fin 5, rawCore r i j=true ↔ C.Adj (x i) (x j) := by
  classical
  let p : Fin 10→Bool := ![decide (C.Adj (x 0) (x 1)),decide (C.Adj (x 0) (x 2)),decide (C.Adj (x 0) (x 3)),decide (C.Adj (x 0) (x 4)),decide (C.Adj (x 1) (x 2)),decide (C.Adj (x 1) (x 3)),decide (C.Adj (x 1) (x 4)),decide (C.Adj (x 2) (x 3)),decide (C.Adj (x 2) (x 4)),decide (C.Adj (x 3) (x 4))]
  refine ⟨rawEncode p,?_⟩
  intro i j
  have he : rawCore (rawEncode p) i j = if i=j then false else p (pairBit i j) := by
    unfold rawCore
    rw [raw_encode_spec]
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [p,pairBit,Fin.ofNat] <;> exact adj_comm C _ _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem choose_centres_five (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (h : (T.filter (branch C T)).card=5) :
    ∃ x : Fin 5 ↪ Fin 21,
      (∀ i, x i∈T ∧ branch C T (x i)) ∧
      ∀ w∈T, (∀ i,w≠x i) → ¬branch C T w := by
  classical
  let B := T.filter (branch C T)
  let E : Fin 5 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; exact h.symm)
  let x : Fin 5 ↪ Fin 21 := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨x,?_,?_⟩
  · intro i
    exact mem_filter.mp (E i).property
  · intro w hw hne hb
    let v : B := ⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
    have he := E.apply_symm_apply v
    exact hne (E.symm v) (congrArg Subtype.val he.symm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem canonical_centres (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (h : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=5) :
    let T := (univ : Finset (Fin 21))\S
    ∃ x : Fin 5 ↪ Fin 21, ∃ e : Fin 10,
      (∀ i, x i∈T ∧ branch C T (x i)) ∧
      (∀ w∈T, (∀ i,w≠x i) → ¬branch C T w) ∧
      ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j) := by
  classical
  dsimp
  let T := (univ : Finset (Fin 21))\S
  obtain ⟨x,hx,hn⟩:=choose_centres_five C T h
  obtain ⟨r,hr⟩:=raw_exists C x
  have hgood := checked_code r
  unfold rawGood at hgood
  obtain ⟨hperm,hcert⟩:=hgood
  let y : Fin 5 ↪ Fin 21 := ⟨x ∘ perm r,x.injective.comp hperm⟩
  have hy (i : Fin 5) : y i∈T ∧ branch C T (y i) := hx (perm r i)
  have hyn (i : Fin 5) : y i∉S := (mem_sdiff.mp (hy i).1).2
  have hsucc : ∀ j : Fin 5, ∃ i, perm r i=j :=
    Finite.surjective_of_injective hperm
  split at hcert
  · refine ⟨y,Fin.ofNat 10 (kind r),hy,?_,?_⟩
    · intro v hv hne
      apply hn v hv
      intro j
      obtain ⟨i,hi⟩:=hsucc j
      exact fun he=>hne i (by change v=x (perm r i); rw [hi]; exact he)
    · intro i j
      rw [←hcert i j]
      exact hr _ _
  · split at hcert
    · exact ((C.isIndepSet_neighborSet_of_triangleFree ht (y 0))
        ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
        (y.injective.ne (by decide)) ((hr _ _).mp hcert.2.2)).elim
    · split at hcert
      · exact (FourBranchStructure.no_branch_square C ht hα S hS hI hg (y 0) (y 1) (y 2) (y 3)
          (hyn 0) (hyn 1) (hyn 2) (hyn 3) (y.injective.ne (by decide)) (y.injective.ne (by decide))
          (hy 0).2 (hy 1).2 (hy 2).2 (hy 3).2 ((hr _ _).mp hcert.1) ((hr _ _).mp hcert.2.1)
          ((hr _ _).mp hcert.2.2.1) ((hr _ _).mp hcert.2.2.2)).elim
      · exact (no_branch_cycle5 C ht hα S hS hI hg y (fun i=>⟨hyn i,(hy i).2⟩)
          (fun i j h=>(hr _ _).mp (hcert i j h))).elim

end FiveCore
open Finset SimpleGraph
open scoped Classical
namespace FiveCorePartition
open NineStarMatching

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem partition (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (x : Fin 5 ↪ Fin 21)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 5 => U.filter (C.Adj (x i))
  let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
  have hU (w : Fin 21) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
    refine ⟨(mem_sdiff.mp hw).1,?_⟩
    intro i h
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hL (i : Fin 5) (w : Fin 21) (hw : w∈L i) :
      w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
  change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have hw := hU w (hL i w hwi).1
    exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
      (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
  · intro w hw v hv hadj
    have hex : ∃ i : Fin 5, w∈L i := by
      rcases mem_union.mp hw with h|h
      · rcases mem_union.mp h with h|h
        · rcases mem_union.mp h with h|h
          · rcases mem_union.mp h with h|h
            · exact ⟨0,h⟩
            · exact ⟨1,h⟩
          · exact ⟨2,h⟩
        · exact ⟨3,h⟩
      · exact ⟨4,h⟩
    obtain ⟨i,hi⟩:=hex
    have hh := hU w (hL i w hi).1
    exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
      (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
  · intro w hw i hadj
    have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
    apply (mem_sdiff.mp hw).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hh)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hh)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hh))
    · exact mem_union_left _ (mem_union_right _ hh)
    · exact mem_union_right _ hh
  · intro w y z hw hy hz hwy hwz
    have hh := hU w (mem_sdiff.mp hw).1
    exact no_branch C T w y z (hn w hh.1 hh.2)
      (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz

end FiveCorePartition
open Finset SimpleGraph
open scoped Classical
namespace FiveCore
open NineStarMatching

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem indexed (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
    (x : Fin 5 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 10) (hc : ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j)) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    ∃ a b c d f : Fin 8, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧
        eligible e a b c d f=true ∧
        ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → edge e a b c d f i j=true := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 5 => U.filter (C.Adj (x i))
  let V := L 0∪L 1∪L 2∪L 3∪L 4
  let R := U\V
  obtain ⟨hdis,hleaf,hres,hm⟩ := FiveCorePartition.partition C T x (fun i=>(hx i).1) hn
  change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
  change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
  change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
  change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
  have hB : B.card=5 := by simp [B,card_image_of_injective _ x.injective]
  have hBT : B⊆T := by
    intro u hu
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    exact (hx i).1
  have hU : U.card=7 := by rw [card_sdiff_of_subset hBT,hB,hT]
  have hLU (i : Fin 5) : L i⊆U := filter_subset _ _
  have hVU : V⊆U := union_subset (union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)) (hLU 4)
  have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 4 (by decide),hdis 1 4 (by decide)⟩,hdis 2 4 (by decide)⟩,hdis 3 4 (by decide)⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
      card_union_of_disjoint (hdis 0 1 (by decide))]
  have hR : R.card=7-V.card := by rw [card_sdiff_of_subset hVU,hU]
  have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card ≤ 7 := by
    have h:=card_le_card hVU
    omega
  let a : Fin 8 := ⟨(L 0).card,by omega⟩
  let b : Fin 8 := ⟨(L 1).card,by omega⟩
  let c : Fin 8 := ⟨(L 2).card,by omega⟩
  let d : Fin 8 := ⟨(L 3).card,by omega⟩
  let f : Fin 8 := ⟨(L 4).card,by omega⟩
  have hdeg (i : Fin 5) :
      2 ≤ (L i).card+((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card := by
    let D := (univ : Finset (Fin 5)).filter (fun j=>core e i j=true)
    have hsub : T.filter (C.Adj (x i))⊆L i∪D.image x := by
      intro u hu
      obtain ⟨huT,ha⟩:=mem_filter.mp hu
      by_cases h : u∈B
      · obtain ⟨j,_,rfl⟩:=mem_image.mp h
        exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc i j).mpr ha⟩,rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huT,h⟩,ha⟩)
    obtain ⟨v,hv,w,hw,hn,hiav,hiaw⟩:=(hx i).2
    have hpair : ({v,w}:Finset (Fin 21))⊆T.filter (C.Adj (x i)) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_filter.mpr ⟨hv,hiav⟩
      · exact mem_filter.mpr ⟨hw,hiaw⟩
    have h2:=card_le_card hpair
    rw [card_insert_of_notMem (by simp [hn]),card_singleton] at h2
    have h3:=card_le_card hsub
    have h4:=card_union_le (L i) (D.image x)
    rw [card_image_of_injective _ x.injective] at h4
    exact h2.trans (h3.trans h4)
  have hcard : ∀ (e : Fin 10) (i : Fin 5) (n : Fin 8),
      2≤n.val+((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card →
      need e i≤n.val := by decide
  have hel : eligible e a b c d f=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hsum,hcard e 0 a (hdeg 0)⟩,hcard e 1 b (hdeg 1)⟩,hcard e 2 c (hdeg 2)⟩,hcard e 3 d (hdeg 3)⟩,hcard e 4 f (hdeg 4)⟩
  obtain ⟨r,hrn,hr,hord⟩:=ExteriorMatchingSimple.pair_order C R hm
  have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrn,hr]
  have hrmem (u : Fin 21) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
  have hbmem (u : Fin 21) : u∈B ↔ ∃ i : Fin 5, x i=u := by simp [B]
  have hUB (u : Fin 21) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
  have hLR (i : Fin 5) (u : Fin 21) (hu : u∈L i) : u∉R := by
    intro h
    apply (mem_sdiff.mp h).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hu)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hu)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
    · exact mem_union_left _ (mem_union_right _ hu)
    · exact mem_union_right _ hu
  let p := [x 0,x 1,x 2,x 3,x 4]
  let p0 := p++(L 0).toList
  let p1 := p0++(L 1).toList
  let p2 := p1++(L 2).toList
  let p3 := p2++(L 3).toList
  let p4 := p3++(L 4).toList
  let l := p4++r
  have hp : p.length=5 := rfl
  have hp0 : p0.length=5+a.val := by simp [p0,hp,a]
  have hp1 : p1.length=5+a.val+b.val := by simp [p1,hp0,b]
  have hp2 : p2.length=5+a.val+b.val+c.val := by simp [p2,hp1,c]
  have hp3 : p3.length=5+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
  have hp4 : p4.length=5+a.val+b.val+c.val+d.val+f.val := by simp [p4,hp3,f]
  have hl : l.length=12 := by
    simp only [l,List.length_append,hp4,hrl,hR,hV,a,b,c,d,f]
    omega
  have hpn : p.Nodup := by
    simp [p,x.injective.ne (show (0:Fin 5)≠1 by decide),
      x.injective.ne (show (0:Fin 5)≠2 by decide),x.injective.ne (show (1:Fin 5)≠2 by decide),x.injective.ne (show (0:Fin 5)≠3 by decide),x.injective.ne (show (1:Fin 5)≠3 by decide),x.injective.ne (show (2:Fin 5)≠3 by decide),x.injective.ne (show (0:Fin 5)≠4 by decide),x.injective.ne (show (1:Fin 5)≠4 by decide),x.injective.ne (show (2:Fin 5)≠4 by decide),x.injective.ne (show (3:Fin 5)≠4 by decide)]
  have hpmem (u : Fin 21) (hu : u∈p) : u∈B := by
    simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have pL (i : Fin 5) (u : Fin 21) (hu : u∈p) (v : Fin 21) (hv : v∈(L i).toList) : u≠v := by
    intro h
    exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
  have LL (i j : Fin 5) (hne : i≠j) (u : Fin 21) (hu : u∈(L i).toList)
      (v : Fin 21) (hv : v∈(L j).toList) : u≠v := by
    intro h
    exact Finset.disjoint_left.mp (hdis i j hne) (mem_toList.mp hu) (h.symm ▸ mem_toList.mp hv)
  have hp0n : p0.Nodup := List.nodup_append.mpr ⟨hpn,(L 0).nodup_toList,pL 0⟩
  have hp1n : p1.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp0n,(L 1).nodup_toList,?_⟩
    intro u hu v hv
    rcases List.mem_append.mp hu with h|h
    · exact pL 1 u h v hv
    · exact LL 0 1 (by decide) u h v hv
  have hp2n : p2.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp1n,(L 2).nodup_toList,?_⟩
    intro u hu v hv
    rcases List.mem_append.mp hu with h|h
    · rcases List.mem_append.mp h with h|h
      · exact pL 2 u h v hv
      · exact LL 0 2 (by decide) u h v hv
    · exact LL 1 2 (by decide) u h v hv
  have hp3n : p3.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp2n,(L 3).nodup_toList,?_⟩
    intro u hu v hv
    rcases List.mem_append.mp hu with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact pL 3 u h v hv
        · exact LL 0 3 (by decide) u h v hv
      · exact LL 1 3 (by decide) u h v hv
    · exact LL 2 3 (by decide) u h v hv
  have hp4n : p4.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp3n,(L 4).nodup_toList,?_⟩
    intro u hu v hv
    rcases List.mem_append.mp hu with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact pL 4 u h v hv
          · exact LL 0 4 (by decide) u h v hv
        · exact LL 1 4 (by decide) u h v hv
      · exact LL 2 4 (by decide) u h v hv
    · exact LL 3 4 (by decide) u h v hv
  have hln : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp4n,hrn,?_⟩
    intro u hu v hv he
    have hvr: v∈R := (hrmem v).mp hv
    subst v
    rcases List.mem_append.mp hu with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
            · exact hLR 0 u (mem_toList.mp h) hvr
          · exact hLR 1 u (mem_toList.mp h) hvr
        · exact hLR 2 u (mem_toList.mp h) hvr
      · exact hLR 3 u (mem_toList.mp h) hvr
    · exact hLR 4 u (mem_toList.mp h) hvr
  let g : Fin 12 ↪ Fin 21 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
  have g0 (i : Fin 12) (hi : i.val < 5) : g i=x ⟨i.val,hi⟩ := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_left (show i.val < p.length by omega)]
    interval_cases hv : i.val  <;> simp [p,hv]
  have gL0 (i : Fin 12) (h0 : 5 ≤ i.val) (h1 : i.val < 5+a.val) : g i∈L 0 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_right (show p.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL1 (i : Fin 12) (h0 : 5+a.val ≤ i.val) (h1 : i.val < 5+a.val+b.val) : g i∈L 1 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_right (show p0.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL2 (i : Fin 12) (h0 : 5+a.val+b.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val) : g i∈L 2 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_right (show p1.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL3 (i : Fin 12) (h0 : 5+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val+d.val) : g i∈L 3 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_left (show i.val < p3.length by omega),
      List.getElem_append_right (show p2.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL4 (i : Fin 12) (h0 : 5+a.val+b.val+c.val+d.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val+d.val+f.val) : g i∈L 4 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p4.length by omega),
      List.getElem_append_right (show p3.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have hsuml : l.length=p4.length+r.length := List.length_append
  have hrl' : r.length=12-(5+a.val+b.val+c.val+d.val+f.val) := by omega
  have gR (i : Fin 12) (h0 : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val) :
      g i=r[i.val-(5+a.val+b.val+c.val+d.val+f.val)]'(by omega) := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_right (show p4.length ≤ i.val by omega)]
    congr 1
    omega
  have gRm (i : Fin 12) (h0 : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val) : g i∈R := by
    rw [gR i h0]
    exact (hrmem _).mp (List.getElem_mem _)
  have gU (i : Fin 12) (hi : 5 ≤ i.val) : g i∈U := by
    by_cases h0 : i.val < 5+a.val
    · exact hLU _ (gL0 i hi h0)
    by_cases h1 : i.val < 5+a.val+b.val
    · exact hLU _ (gL1 i (by omega) h1)
    by_cases h2 : i.val < 5+a.val+b.val+c.val
    · exact hLU _ (gL2 i (by omega) h2)
    by_cases h3 : i.val < 5+a.val+b.val+c.val+d.val
    · exact hLU _ (gL3 i (by omega) h3)
    by_cases h4 : i.val < 5+a.val+b.val+c.val+d.val+f.val
    · exact hLU _ (gL4 i (by omega) h4)
    exact (mem_sdiff.mp (gRm i (by omega))).1
  refine ⟨a,b,c,d,f,rfl,rfl,rfl,rfl,rfl,hel,g,?_⟩
  have symm : ∀ i j : Fin 12, edge e a b c d f i j=edge e a b c d f j i := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp only [edge,if_neg h,if_neg (Ne.symm h)]
      rw [min_comm j i,max_comm j i]
  suffices hh : ∀ i j : Fin 12, i < j → C.Adj (g i) (g j) → edge e a b c d f i j=true by
    intro i j hadj
    rcases lt_trichotomy i j with hi|rfl|hj
    · exact hh i j hi hadj
    · exact (hadj.ne rfl).elim
    · rw [symm]
      exact hh j i hj hadj.symm
  intro i j hij ha
  have hv : i.val < j.val := hij
  have hne : i≠j := ne_of_lt hij
  simp only [edge,if_neg hne,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
  by_cases hj : j.val < 5
  · rw [if_pos hj]
    have hi : i.val < 5 := by omega
    rw [g0 i hi,g0 j hj] at ha
    have hfi : Fin.ofNat 5 i.val = (⟨i.val,hi⟩ : Fin 5) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
    have hfj : Fin.ofNat 5 j.val = (⟨j.val,hj⟩ : Fin 5) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
    rw [hfi,hfj]
    exact (hc _ _).mpr ha
  rw [if_neg hj]
  by_cases hi : i.val < 5
  · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
    have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
    have f0 (k : Fin 5) (h : g j∈L k) (u : Fin 5) (hu : g j∈L u) : k=u := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis k u hne) h hu
    by_cases h0 : j.val < 5+a.val
    · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
      have eq0 := congrArg Fin.val he
      change i.val=0 at eq0
      simp [eq0,h0]
    by_cases h1 : j.val < 5+a.val+b.val
    · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
      have eq1 := congrArg Fin.val he
      change i.val=1 at eq1
      simp [eq1,h0,h1]
      omega
    by_cases h2 : j.val < 5+a.val+b.val+c.val
    · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
      have eq2 := congrArg Fin.val he
      change i.val=2 at eq2
      simp [eq2,h0,h1,h2]
      omega
    by_cases h3 : j.val < 5+a.val+b.val+c.val+d.val
    · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
      have eq3 := congrArg Fin.val he
      change i.val=3 at eq3
      simp [eq3,h0,h1,h2,h3]
      omega
    by_cases h4 : j.val < 5+a.val+b.val+c.val+d.val+f.val
    · have he := f0 _ hLj 4 (gL4 j (by omega) h4)
      have eq4 := congrArg Fin.val he
      change i.val=4 at eq4
      simp [eq4,h0,h1,h2,h3,h4]
      omega
    · exact (hres _ (gRm j (by omega)) _ had).elim
  have hji : 5 ≤ j.val := by omega
  have hi3 : 5 ≤ i.val := by omega
  have hiR : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val := by
    by_contra hh
    by_cases h0 : i.val < 5+a.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 h0))))) _ (gU j hji) ha
    by_cases h1 : i.val < 5+a.val+b.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) h1))))) _ (gU j hji) ha
    by_cases h2 : i.val < 5+a.val+b.val+c.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) h2)))) _ (gU j hji) ha
    by_cases h3 : i.val < 5+a.val+b.val+c.val+d.val
    · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL3 i (by omega) h3))) _ (gU j hji) ha
    exact hleaf _ (mem_union_right _ (gL4 i (by omega) (by omega))) _ (gU j hji) ha
  have hjR : 5+a.val+b.val+c.val+d.val+f.val ≤ j.val := by omega
  have ha' := ha
  rw [gR i hiR,gR j hjR] at ha'
  have hpair := hord _ _ _ _ ha' 
  simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,hiR,hjR,hpair]

end FiveCore
open Finset
open scoped Classical
namespace FiveCore
def gen (e : Fin 10) (a : Fin 8) : List (Fin 8×Fin 8×Fin 8×Fin 8) :=
  (((List.range (8-a.val)).flatMap fun b =>
    (List.range (8-a.val-b)).flatMap fun c =>
    (List.range (8-a.val-b-c)).flatMap fun d =>
    (List.range (8-a.val-b-c-d)).map fun f =>
      (Fin.ofNat 8 b,Fin.ofNat 8 c,Fin.ofNat 8 d,Fin.ofNat 8 f))).filter
        (fun (b,c,d,f)=>eligible e a b c d f)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem gen_complete (e : Fin 10) (a b c d f : Fin 8) (h : eligible e a b c d f=true) :
    (b,c,d,f)∈gen e a := by
  have hh := h
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨hs,ha⟩,hb⟩,hc⟩,hd⟩,hf⟩
  apply List.mem_filter.mpr
  refine ⟨?_,h⟩
  apply List.mem_flatMap.mpr
  refine ⟨b.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨d.val,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨f.val,List.mem_range.mpr (by omega),?_⟩
  simp [Fin.ofNat,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt c.isLt,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt f.isLt]

def listGood (e : Fin 10) (a : Fin 8) (rows : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat)) : Prop :=
  rows.map Prod.fst=gen e a ∧
  rows.all (fun r=>decide (good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 r.2))=true
instance (e : Fin 10) (a : Fin 8) (rows : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat)) :
    Decidable (listGood e a rows) := by unfold listGood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem list_complete (e : Fin 10) (a b c d f : Fin 8) (h : eligible e a b c d f=true)
    (rows : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat)) (ok : listGood e a rows) :
    ∃ n, good e a b c d f n := by
  obtain ⟨he,ha⟩:=ok
  have hm := gen_complete e a b c d f h
  rw [←he] at hm
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp hm
  have hg:=List.all_eq_true.mp ha r hr
  have hg' : good e a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 r.2 := of_decide_eq_true hg
  exact ⟨r.2,by simpa only [heq] using hg'⟩
end FiveCore
namespace FiveCore
def listRows0 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[],[],[],[],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck0 (a : Fin 8) : listGood 0 a (listRows0 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows1 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[],[],[],[],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck1 (a : Fin 8) : listGood 1 a (listRows1 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows2 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((1,1,2,2),12518304598071),((1,1,2,3),6060844452425),((1,1,3,2),6271300864055),((1,2,2,2),6271619532320),((2,1,2,2),8470642722064)],[((1,1,2,2),5990239586616)],[],[],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck2 (a : Fin 8) : listGood 2 a (listRows2 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows3 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((1,1,1,2),6298456831520),((1,1,1,3),12591336872001),((1,1,1,4),12821406570497),((1,1,2,2),12518304598071),((1,1,2,3),9220070136393),((1,1,3,2),10494656521488),((1,2,1,2),12660038518566),((1,2,1,3),8262275652169),((1,2,2,2),8158731310384),((1,3,1,2),9326157182224),((2,1,1,2),12660073121301),((2,1,1,3),7162747320905),((2,1,2,2),6990500210480),((2,2,1,2),6990231714080),((3,1,1,2),8157657643040)],[((1,1,1,2),12659187623316),((1,1,1,3),6063271864641),((1,1,2,2),5990239586616),((1,2,1,2),6131973507111),((2,1,1,2),6132008109846)],[((1,1,1,2),7230618449316)],[],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck3 (a : Fin 8) : listGood 3 a (listRows3 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows4 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((1,1,1,1),12822699529761),((1,1,1,2),6298958571590),((1,1,1,3),12591336872001),((1,1,1,4),12821406570497),((1,1,2,1),6298724738870),((1,1,2,2),12518304598071),((1,1,2,3),9217022589513),((1,1,3,1),12801521768241),((1,1,3,2),12515557353527),((1,1,4,1),11649216042753),((1,2,1,1),6298456307240),((1,2,1,2),12660038518566),((1,2,1,3),8259244878409),((1,2,2,1),12801503934246),((1,2,2,2),8158730786869),((1,2,3,1),8469698210104),((1,3,1,1),12801304647201),((1,3,1,2),12726010685222),((1,3,2,1),11768232974118),((1,4,1,1),10476694230529),((2,1,1,1),8497211127064),((2,1,1,2),12660073121301),((2,1,1,3),7159752120905),((2,1,2,1),12801538536981),((2,1,2,2),6990499686455),((2,1,3,1),7370205452600),((2,2,1,1),12801304634901),((2,2,1,2),6990231254825),((2,2,2,1),6985918465835),((2,3,1,1),7370225309735),((3,1,1,1),12801036158226),((3,1,1,2),12726030542357),((3,1,2,1),11768252831253),((3,2,1,1),10668760073749),((4,1,1,1),9304168174850)],[((1,1,1,1),6298913695521),((1,1,1,2),12659187623316),((1,1,1,3),6063271864641),((1,1,2,1),12800921539971),((1,1,2,2),5990239586616),((1,1,3,1),6273456760881),((1,2,1,1),12801475183986),((1,2,1,2),6131973507111),((1,2,2,1),6273438922791),((1,3,1,1),6273239639841),((2,1,1,1),12801477342561),((2,1,1,2),6132008109846),((2,1,2,1),6273473525526),((2,2,1,1),6273239623446),((3,1,1,1),6272971150866)],[((1,1,1,1),12531180730401),((1,1,1,2),7230618449316),((1,1,2,1),7372352365971),((1,2,1,1),7372906009986),((2,1,1,1),7372908168561)],[((1,1,1,1),8133403707681)],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck4 (a : Fin 8) : listGood 4 a (listRows4 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows5 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[],[((1,1,1,2),12483377588001),((1,1,1,3),6063271275081),((1,1,2,2),6273491298081),((1,2,1,2),7372985030960),((2,1,1,2),9571990395184)],[((1,1,1,2),10671484139553)],[],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck5 (a : Fin 8) : listGood 5 a (listRows5 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows6 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((0,1,1,2),12822729147681),((0,1,1,3),6298941790279),((0,1,1,4),12522531412039),((0,1,1,5),12822747690512),((0,1,2,2),6298456823344),((0,1,2,3),12589176854856),((0,1,2,4),8051723233608),((0,1,3,2),12799633266486),((0,1,3,3),9305938004553),((0,1,4,2),10477225248033),((0,2,1,2),8497211639073),((0,2,1,3),12516463348040),((0,2,1,4),7093961251144),((0,2,2,2),12799951926561),((0,2,2,3),6990231836464),((0,2,3,2),6990500206384),((0,3,1,2),12799951963685),((0,3,1,3),8133463251529),((0,3,2,2),10494656513313),((0,4,1,2),9304430745904),((1,1,1,2),6298941278000),((1,1,1,3),12591336347976),((1,1,1,4),12822497080592),((1,1,2,2),12801556305441),((1,1,2,3),9325888757778),((1,1,3,2),10494656471058),((1,2,1,2),12659320247841),((1,2,1,3),6060853914185),((1,2,2,2),6271317665840),((1,3,1,2),6271619565350),((2,1,1,2),12659051820306),((2,1,1,3),7089741302345),((2,1,2,2),7089207683120),((2,2,1,2),7373002409330),((3,1,1,2),8158328820995)],[((0,1,1,2),6298959103521),((0,1,1,3),12518339664200),((0,1,1,4),12822229755137),((0,1,2,2),12517854762800),((0,1,2,3),5919406258761),((0,1,3,2),6271300868151),((0,2,1,2),12801538414640),((0,2,1,3),8157657661699),((0,2,2,2),6271619532321),((0,3,1,2),9326156943619),((1,1,1,2),12483377588001),((1,1,1,3),6063271275081),((1,1,2,2),6273491298081),((1,2,1,2),7372985030960),((2,1,1,2),6130986812946)],[((0,1,1,2),12586037380355),((0,1,1,3),7162754636361),((0,1,2,2),7372967875971),((0,2,1,2),7230673168161),((1,1,1,2),8256727192835)],[((0,1,1,2),8158614029586)],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck6 (a : Fin 8) : listGood 6 a (listRows6 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows7 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((1,1,1,1),12822699529761),((1,1,1,2),6298941273920),((1,1,1,3),12591336347976),((1,1,1,4),12822745470497),((1,1,2,1),6298672777520),((1,1,2,2),12801556305441),((1,1,2,3),9220038228288),((1,1,3,1),12801521309751),((1,1,3,2),12518036121392),((1,1,4,1),11650019120673),((1,2,1,1),6298957924400),((1,2,1,2),12659320247841),((1,2,1,3),8047563926089),((1,2,2,1),12801036277281),((1,2,2,2),8158730803249),((1,2,3,1),8047346870584),((1,3,1,1),12801304647201),((1,3,1,2),9305937557824),((1,3,2,1),9305669061424),((1,4,1,1),10478484015664),((2,1,1,1),8497963288624),((2,1,1,2),12659051820306),((2,1,1,3),7089786214985),((2,1,2,1),12800767849746),((2,1,2,2),6990499706930),((2,1,3,1),7089569159480),((2,2,1,1),12801477342741),((2,2,1,2),6978099886400),((2,2,2,1),6977831390000),((2,3,1,1),7372663924775),((3,1,1,1),12801036158226),((3,1,1,2),8133462866240),((3,1,2,1),8133194369840),((3,2,1,1),10670712268309),((4,1,1,1),9305945426480)],[((1,1,1,1),6298913695521),((1,1,1,2),12483377588001),((1,1,1,3),6063271275081),((1,1,2,1),12479635154721),((1,1,2,2),6273491298081),((1,1,3,1),6273456236856),((1,2,1,1),12801243572001),((1,2,1,2),6131255240481),((1,2,2,1),6272971269921),((1,3,1,1),6273239639841),((2,1,1,1),12800975144466),((2,1,1,2),6130986812946),((2,1,2,1),6272702842386),((2,2,1,1),6273396541206),((3,1,1,1),6272971150866)],[((1,1,1,1),12531180730401),((1,1,1,2),6990382921761),((1,1,2,1),6986640488481),((1,2,1,1),7372674398241),((2,1,1,1),7372405970706)],[((1,1,1,1),8133403707681)],[],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck7 (a : Fin 8) : listGood 7 a (listRows7 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows8 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((0,1,1,1),6298979819779),((0,1,1,2),12822729147681),((0,1,1,3),6298941790279),((0,1,1,4),12822747690512),((0,1,1,5),12822747690512),((0,1,2,1),12822495245601),((0,1,2,2),6133239228214),((0,1,2,3),12589176854856),((0,1,2,4),12822496024112),((0,1,3,1),6298724734774),((0,1,3,2),12799633266486),((0,1,3,3),9151351646793),((0,1,4,1),12749448038928),((0,1,4,2),10478484068928),((0,1,5,1),11649936411408),((0,2,1,1),12822226760481),((0,2,1,2),7396866163969),((0,2,1,3),12531224549704),((0,2,1,4),12822229746977),((0,2,2,1),7397167035649),((0,2,2,2),12799951926561),((0,2,2,3),6978100271689),((0,2,3,1),12531007494199),((0,2,3,2),6990499682359),((0,2,4,1),11649691157793),((0,3,1,1),8133503385859),((0,3,1,2),12602384356609),((0,3,1,3),8133463251529),((0,3,2,1),12602685228289),((0,3,2,2),8157394076929),((0,3,3,1),8133246196024),((0,4,1,1),12676153774339),((0,4,1,2),9303867303169),((0,4,2,1),9304168174849),((0,5,1,1),10477131571459),((1,1,1,1),12822699529761),((1,1,1,2),6298941273920),((1,1,1,3),12591336347976),((1,1,1,4),12822497080592),((1,1,2,1),6298672777520),((1,1,2,2),12801556305441),((1,1,2,3),9220037573193),((1,1,3,1),12801521309751),((1,1,3,2),12518035597367),((1,1,4,1),11651027977488),((1,2,1,1),6298957924400),((1,2,1,2),12659320247841),((1,2,1,3),8259244878409),((1,2,2,1),12801036277281),((1,2,2,2),8158730786869),((1,2,3,1),8469698210104),((1,3,1,1),12801304647201),((1,3,1,2),9325625169409),((1,3,2,1),9321047152129),((1,4,1,1),10476694230529),((2,1,1,1),7398440978480),((2,1,1,2),12659051820306),((2,1,1,3),7089786214985),((2,1,2,1),12800767849746),((2,1,2,2),6990499706930),((2,1,3,1),7089569159480),((2,2,1,1),12801477342741),((2,2,1,2),6978099886400),((2,2,2,1),6977831390000),((2,3,1,1),7372663924775),((3,1,1,1),12801036158226),((3,1,1,2),8133462866240),((3,1,2,1),8133194369840),((3,2,1,1),8133479516720),((4,1,1,1),9305945426480)],[((0,1,1,1),12822699533586),((0,1,1,2),6298959103521),((0,1,1,3),12591323814216),((0,1,1,4),12822229755137),((0,1,2,1),6298725201441),((0,1,2,2),12801556309266),((0,1,2,3),6060844456521),((0,1,3,1),12801508775991),((0,1,3,2),6271300868151),((0,1,4,1),11649691165953),((0,2,1,1),6298456720161),((0,2,1,2),12659242341921),((0,2,1,3),8157393032449),((0,2,2,1),12800975144481),((0,2,2,2),6271619532321),((0,2,3,1),8152816059649),((0,3,1,1),12801304647201),((0,3,1,2),9303867303169),((0,3,2,1),9304168174849),((0,4,1,1),10476879913219),((1,1,1,1),6298913695521),((1,1,1,2),12483377588001),((1,1,1,3),6063271275081),((1,1,2,1),12479635154721),((1,1,2,2),6273491298081),((1,1,3,1),6273456236856),((1,2,1,1),12801243572001),((1,2,1,2),6131255240481),((1,2,2,1),6272971269921),((1,3,1,1),6273239639841),((2,1,1,1),12800975144466),((2,1,1,2),6130986812946),((2,1,2,1),6272702842386),((2,2,1,1),6273396541206),((3,1,1,1),6272971150866)],[((0,1,1,1),7398425326866),((0,1,1,2),12552097068306),((0,1,1,3),7162754636361),((0,1,2,1),12548354635026),((0,1,2,2),7373002929426),((0,1,3,1),7372939598136),((0,2,1,1),12530739548961),((0,2,1,2),7230673168161),((0,2,2,1),7372405970721),((0,3,1,1),7372751263521),((1,1,1,1),12531180730401),((1,1,1,2),6990382921761),((1,1,2,1),6986640488481),((1,2,1,1),7372674398241),((2,1,1,1),7372405970706)],[((0,1,1,1),12604195177746),((0,1,1,2),8158614029586),((0,1,2,1),8154871596306),((0,2,1,1),8132978320161),((1,1,1,1),8133403707681)],[((0,1,1,1),9305929782546)],[],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck8 (a : Fin 8) : listGood 8 a (listRows8 a) := by decide +revert
end FiveCore
namespace FiveCore
def listRows9 (a : Fin 8) : List ((Fin 8×Fin 8×Fin 8×Fin 8)×Nat) := ![[((0,0,1,1),12822748865841),((0,0,1,2),6298460889408),((0,0,1,3),12822711969606),((0,0,1,4),10477231222817),((0,0,1,5),12822748934177),((0,0,1,6),12822748934177),((0,0,2,1),8497215643697),((0,0,2,2),12822226871601),((0,0,2,3),7398368499783),((0,0,2,4),12822229884977),((0,0,2,5),12822229884977),((0,0,3,1),12822494848565),((0,0,3,2),10696349812277),((0,0,3,3),12604137298248),((0,0,3,4),12822358623797),((0,0,4,1),9304436982048),((0,0,4,2),12677239349568),((0,0,4,3),9305870850633),((0,0,5,1),12749448560928),((0,0,5,2),10478484595008),((0,0,6,1),11649936998688),((0,1,1,1),6298460897584),((0,1,1,2),12822226875681),((0,1,1,3),10477231222817),((0,1,1,4),12822229889057),((0,1,1,5),12822229889057),((0,1,2,1),12822745859360),((0,1,2,2),8150644204833),((0,1,2,3),12599842335048),((0,1,2,4),12814407271712),((0,1,3,1),9305510461728),((0,1,3,2),12805447194422),((0,1,3,3),9301575887433),((0,1,4,1),12750271365408),((0,1,4,2),10494656144673),((0,1,5,1),11651028173088),((0,2,1,1),12822495245601),((0,2,1,2),7398441031744),((0,2,1,3),12539714426944),((0,2,1,4),12822208677152),((0,2,2,1),7398174754609),((0,2,2,2),12552197134129),((0,2,2,3),12817913713952),((0,2,3,1),12552315098929),((0,2,3,2),10494387713313),((0,2,4,1),11649750693153),((0,3,1,1),8158982472979),((0,3,1,2),12604210878784),((0,3,1,3),8146231384384),((0,3,2,1),12603944601649),((0,3,2,2),8158730803249),((0,3,3,1),8158832056369),((0,4,1,1),12676231107859),((0,4,1,2),9305945479744),((0,4,2,1),9305679202609),((0,5,1,1),10477224633619),((1,0,1,1),6298978690880),((1,0,1,2),12821958451731),((1,0,1,3),6298942318400),((1,0,1,4),12822748792082),((1,0,1,5),12822748792082),((1,0,2,1),12822699533586),((1,0,2,2),6298958964800),((1,0,2,3),12588908423496),((1,0,2,4),12821021812757),((1,0,3,1),6298724738870),((1,0,3,2),12799364835126),((1,0,3,3),9147057728073),((1,0,4,1),12801452562230),((1,0,4,2),10478484007488),((1,0,5,1),11649936345888),((1,1,1,1),12822699533586),((1,1,1,2),6298959095360),((1,1,1,3),12591318591816),((1,1,1,4),12821406550037),((1,1,2,1),6298975815200),((1,1,2,2),12801521309751),((1,1,2,3),9147040954953),((1,1,3,1),12801521309751),((1,1,3,2),10494656140833),((1,1,4,1),11651026863648),((1,2,1,1),6298975815200),((1,2,1,2),12801555912486),((1,2,1,3),8262260517184),((1,2,2,1),12726349309476),((1,2,2,2),8158730803249),((1,2,3,1),8158832056369),((1,3,1,1),12801304254246),((1,3,1,2),9306006182464),((1,3,2,1),9305772284209),((1,4,1,1),10477224614449),((2,0,1,1),12822226760211),((2,0,1,2),7398441035840),((2,0,1,3),12531225143360),((2,0,1,4),12822229746962),((2,0,2,1),6990733977920),((2,0,2,2),12799951926546),((2,0,2,3),6978100930880),((2,0,3,1),12531007498295),((2,0,3,2),6990499686455),((2,0,4,1),7372882401335),((2,1,1,1),7398442092320),((2,1,1,2),12799951926546),((2,1,1,3),7162782833225),((2,1,2,1),12799666521621),((2,1,2,2),6982412674880),((2,1,3,1),7372932282680),((2,2,1,1),12799967393301),((2,2,1,2),6990231279395),((2,2,2,1),6986724296480),((2,3,1,1),7299754121255),((3,0,1,1),8133502249280),((3,0,1,2),12604210882880),((3,0,1,3),8133463910720),((3,0,2,1),12602930899520),((3,0,2,2),8133480557120),((3,0,3,1),8133246200120),((3,1,1,1),12604211939360),((3,1,1,2),8133480687680),((3,1,2,1),8133497407520),((3,2,1,1),8133497407520),((4,0,1,1),12676152633920),((4,0,1,2),9305945483840),((4,0,2,1),9304412859200),((4,1,1,1),9305946540320),((5,0,1,1),10477130427200)],[((0,0,1,1),6298979804721),((0,0,1,2),12822147003650),((0,0,1,3),6298941859911),((0,0,1,4),12522549237831),((0,0,1,5),12822747559457),((0,0,2,1),12821940568580),((0,0,2,2),6298456827441),((0,0,2,3),12588639988040),((0,0,2,4),12822495897137),((0,0,3,1),6298725197361),((0,0,3,2),12799096399670),((0,0,3,3),12440542746422),((0,0,4,1),12749453399298),((0,0,4,2),10475990722053),((0,0,5,1),11649942820098),((0,1,1,1),12822415435010),((0,1,1,2),6298456831521),((0,1,1,3),12591336282440),((0,1,1,4),12822495901217),((0,1,2,1),6298725197361),((0,1,2,2),12659250453065),((0,1,2,3),12818719004192),((0,1,3,1),12801502505015),((0,1,3,2),12440744077367),((0,1,4,1),11649216026373),((0,2,1,1),6298725201441),((0,2,1,2),12799096358435),((0,2,1,3),8146231384384),((0,2,2,1),12728307570470),((0,2,2,2),8150643202624),((0,2,3,1),8472444364849),((0,3,1,1),12728307570470),((0,3,1,2),9306006182464),((0,3,2,1),9305772284209),((0,4,1,1),10477206854464),((1,0,1,1),12822180557331),((1,0,1,2),6298188411411),((1,0,1,3),12482941317651),((1,0,1,4),12822229746962),((1,0,2,1),7397413720580),((1,0,2,2),12482408314386),((1,0,2,3),6060576025161),((1,0,3,1),12547079512580),((1,0,3,2),7370258851895),((1,0,4,1),11649422726658),((1,1,1,1),6298913699346),((1,1,1,2),12482408314386),((1,1,1,3),6063253518921),((1,1,2,1),12546549773570),((1,1,2,2),6273456236856),((1,1,3,1),7372932282680),((1,2,1,1),12799967393046),((1,2,1,2),6273490839591),((1,2,2,1),7299754121255),((1,3,1,1),6273239181351),((2,0,1,1),6298456719891),((2,0,1,2),12483209626131),((2,0,1,3),8262280817225),((2,0,2,1),12800975144466),((2,0,2,2),6271619532306),((2,0,3,1),8153344815620),((2,1,1,1),12800975144466),((2,1,1,2),6271619532306),((2,1,2,1),6271334061846),((2,2,1,1),6271634933526),((3,0,1,1),12675901006340),((3,0,1,2),9305377252610),((3,0,2,1),9304168174850),((3,1,1,1),9305645683970),((4,0,1,1),10476878803460)],[((0,0,1,1),12822208938500),((0,0,1,2),6990751868721),((0,0,1,3),12531224619336),((0,0,1,4),7093979076936),((0,0,2,1),7398174762801),((0,0,2,2),12658517906690),((0,0,2,3),6978100341321),((0,0,3,1),12531008022321),((0,0,3,2),6990500210481),((0,0,4,1),11649691161858),((0,1,1,1),7398174766881),((0,1,1,2),12657933719045),((0,1,1,3),7162748369481),((0,1,2,1),12727238423810),((0,1,2,2),6990500210481),((0,1,3,1),7372967860536),((0,2,1,1),12727238161925),((0,2,1,2),6990500214561),((0,2,2,1),6985918560036),((0,3,1,1),7372750805031),((1,0,1,1),8497193652740),((1,0,1,2),12659007460610),((1,0,1,3),6989963428371),((1,0,2,1),12616067293700),((1,0,2,2),8329208702210),((1,0,3,1),7372939536696),((1,1,1,1),12727726933250),((1,1,1,2),8328624514565),((1,1,2,1),8397929219330),((1,2,1,1),8397928957445),((2,0,1,1),12530739548691),((2,0,1,2),6990231736851),((2,0,2,1),9321844158980),((2,1,1,1),7372405970706),((3,0,1,1),10477207138820)],[((0,0,1,1),8133503363121),((0,0,1,2),12602948790321),((0,0,1,3),8133463321161),((0,0,2,1),12603944609841),((0,0,2,2),8132978419761),((0,0,3,1),8133246789681),((0,1,1,1),12603944613921),((0,1,1,2),8132978423841),((0,1,2,1),8133246789681),((0,2,1,1),8133246793761),((1,0,1,1),12603676201491),((1,0,1,2),8131341232146),((1,0,2,1),8133403711506),((1,1,1,1),8133403711506),((2,0,1,1),8132978319891)],[((0,0,1,1),12676153747761),((0,0,1,2),9304430750001),((0,0,2,1),9305679210801),((0,1,1,1),9305679214881),((1,0,1,1),9305410806291)],[((0,0,1,1),10477131541041)],[],[]] a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem listCheck9 (a : Fin 8) : listGood 9 a (listRows9 a) := by decide +revert
end FiveCore
namespace FiveCore
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem complete (e : Fin 10) (a b c d f : Fin 8) (h : eligible e a b c d f=true) : ∃ n, good e a b c d f n := by
  fin_cases e
  · exact list_complete _ _ _ _ _ _ h _ (listCheck0 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck1 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck2 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck3 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck4 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck5 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck6 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck7 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck8 a)
  · exact list_complete _ _ _ _ _ _ h _ (listCheck9 a)
end FiveCore
open Finset SimpleGraph
open scoped Classical
namespace FiveCore
open NineStarMatching
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem five_branches (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hB : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=5) :
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  let T := (univ : Finset (Fin 21))\S
  have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
  obtain ⟨x,e,hx,hn,hc⟩:=canonical_centres C ht hα S hS hI (hgate S hS hI) hB
  obtain ⟨a,b,c,d,f,ha,hb,hd,hf,hz,hel,g,hs⟩:=indexed C T hT x hx hn e hc
  obtain ⟨n,hi,hm⟩:=complete e a b c d f hel
  let f' (i : Fin 11) := g (decode n i.val)
  have hf' : Function.Injective f' := g.injective.comp hi
  refine ⟨⟨⟨f',?_⟩,hf'⟩⟩
  intro i j hij
  refine (compl_adj C _ _).mpr ⟨fun hh=>hij.1 (hf' hh),?_⟩
  intro hadj
  exact Bool.noConfusion (hij.2.symm.trans (hm i j (hs _ _ hadj)))
end FiveCore
end OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1
open OMA.P_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1
open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro C ht hd ha he hdeg hgate hmin hfive
  obtain ⟨S,hS,hI,hB⟩:=hfive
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
  apply FiveCore.five_branches C ht ha hall S hS hI
  rw [hEq]
  exact hB
