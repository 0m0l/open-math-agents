import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
/-! Three exterior branch vertices. Private leaf lists and an overgraph
consisting of consecutive pairs normalize the remaining vertices.
Each of the finite models has an embedding certificate or an independent
set of size ten, except the three orders of one path with leaf sizes 1,4,4.
The last model violates the old attachment gate. All checks use kernel reduction. -/
open Finset SimpleGraph
open scoped Classical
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
/-- A finite graph of maximum degree one can be listed in consecutive pairs,
with its isolated vertices following the pairs. -/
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

theorem no_branch (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (a b c : Fin 21)
    (hn : ¬branch C T a) (hb : b∈T) (hc : c∈T) (hab : C.Adj a b) (hac : C.Adj a c) : b=c := by
  by_contra h
  exact hn ⟨b,hb,c,hc,h,hab,hac⟩

end NineStarMatching
namespace NineStarMatching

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

/-- The no-gate premise on every independent nine-set. -/
def allNoGate (C : SimpleGraph (Fin 21)) : Prop :=
  ∀ S : Finset (Fin 21), S.card=9 → C.IsIndepSet (S : Set (Fin 21)) →
    ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b

/-- A sufficient low-low gate does not need the adjacency bit. -/
theorem not_two_low (C : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (a b : Fin 21) (ha : a∉S) (hb : b∉S) (hne : a≠b)
    (hlo : (S.filter (C.Adj a)).card≤3) : 4≤(S.filter (C.Adj b)).card := by
  by_contra h
  exact hg a b ha hb hne (Or.inl ⟨hlo,by omega⟩)

/-- A low attachment of at most two, on a nonedge, excludes a second attachment at most four. -/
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

theorem adj_attach_disjoint (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (a b : Fin 21) (hab : C.Adj a b) :
    Disjoint (S.filter (C.Adj a)) (S.filter (C.Adj b)) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (C.isIndepSet_neighborSet_of_triangleFree ht u)
    (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm hab.ne hab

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

/-- Under the old pair-gate exclusion, three branching centres forming a path
force the two end attachments to have size four. -/
theorem end_attachment_four (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 21)) (hS : S.card=9)
    (hg : ∀ a b : Fin 21, a∉S → b∉S → a≠b → ¬TwoAttachment.graphGate C S a b)
    (x y z : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S) (hyz : y≠z)
    (hxy : C.Adj x y) (hxz : C.Adj x z)
    (hxb : branch C ((univ : Finset (Fin 21)) \ S) x)
    (hyb : branch C ((univ : Finset (Fin 21)) \ S) y)
    (hzb : branch C ((univ : Finset (Fin 21)) \ S) z) :
    (S.filter (C.Adj y)).card=4 ∧ (S.filter (C.Adj z)).card=4 := by
  classical
  let A := S.filter (C.Adj x)
  let B := S.filter (C.Adj y)
  let D := S.filter (C.Adj z)
  have high (a : Fin 21) (ha : a∉S)
      (hbr : branch C ((univ : Finset (Fin 21)) \ S) a) :
      (S.filter (C.Adj a)).card≤4 := by
    by_contra h
    exact large_attachment_not_branch C ht S hS hg a ha (by omega) hbr
  have hA : A.card≤4 := high x hx hxb
  have hB : B.card≤4 := high y hy hyb
  have hD : D.card≤4 := high z hz hzb
  have hnyz : ¬C.Adj y z := (C.isIndepSet_neighborSet_of_triangleFree ht x) hxy hxz hyz
  have hBd : B⊆S\A := by
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun hv=>Finset.disjoint_left.mp
      (adj_attach_disjoint C ht S x y hxy) hv hu⟩
  have hDd : D⊆S\A := by
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun hv=>Finset.disjoint_left.mp
      (adj_attach_disjoint C ht S x z hxz) hv hu⟩
  have hI : S.filter (fun u=>C.Adj y u ∧ C.Adj z u)=B∩D := by ext u; simp [B,D]; tauto
  have hsum := card_union_add_card_inter B D
  have hU := card_le_card (union_subset hBd hDd)
  rw [card_sdiff_of_subset (filter_subset _ _),hS] at hU
  change (B∪D).card≤9-A.card at hU
  have hBy : B.card=4 := by
    by_contra h
    have hb3 : B.card≤3 := by omega
    have ha4 : 4≤A.card := not_two_low C S hg y x hy hx hxy.ne.symm hb3
    have hd4 : 4≤D.card := not_two_low C S hg y z hy hz hyz hb3
    have hcontra : 1≤(B∩D).card ∨ B.card≤2 := by omega
    apply hg y z hy hz hyz
    unfold TwoAttachment.graphGate TwoAttachment.gate
    rw [hI]
    change (B.card≤3 ∧ D.card≤3) ∨ (decide (C.Adj y z)=false ∧ _)
    simp only [decide_eq_false_iff_not.mpr hnyz,true_and]
    change (B.card≤3 ∧ D.card≤3) ∨ ((B.card≤2 ∧ D.card≤4) ∨ (D.card≤2 ∧ B.card≤4) ∨
      (B.card=3 ∧ D.card=4 ∧ 1≤(B∩D).card) ∨ (B.card=4 ∧ D.card=3 ∧ 1≤(B∩D).card) ∨
      (B.card=4 ∧ D.card=4 ∧ (B∩D).card=4))
    omega
  have hDz : D.card=4 := by
    by_contra h
    have hd3 : D.card≤3 := by omega
    have ha4 : 4≤A.card := not_two_low C S hg z x hz hx hxz.ne.symm hd3
    have hcontra : 1≤(B∩D).card ∨ D.card≤2 := by omega
    apply hg y z hy hz hyz
    unfold TwoAttachment.graphGate TwoAttachment.gate
    rw [hI]
    change (B.card≤3 ∧ D.card≤3) ∨ (decide (C.Adj y z)=false ∧ _)
    simp only [decide_eq_false_iff_not.mpr hnyz,true_and]
    change (B.card≤3 ∧ D.card≤3) ∨ ((B.card≤2 ∧ D.card≤4) ∨ (D.card≤2 ∧ B.card≤4) ∨
      (B.card=3 ∧ D.card=4 ∧ 1≤(B∩D).card) ∨ (B.card=4 ∧ D.card=3 ∧ 1≤(B∩D).card) ∨
      (B.card=4 ∧ D.card=4 ∧ (B∩D).card=4))
    omega
  exact ⟨hBy,hDz⟩


/-- The exceptional three-centre path with private leaf counts four, one,
four cannot occur outside an independent nine-set under the old no-pair-gate
hypothesis. Only the indicated local incidences are required. -/
theorem exceptional_path_leaves_impossible
    (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : allNoGate C)
    (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (x y z w : Fin 21) (hx : x∉S) (hy : y∉S) (hz : z∉S)
    (hyz : y≠z) (hxy : C.Adj x y) (hxz : C.Adj x z) (hxw : C.Adj x w)
    (Y Z : Finset (Fin 21)) (hY : Y.card=4) (hZ : Z.card=4)
    (hYy : ∀ p∈Y,C.Adj y p) (hZz : ∀ p∈Z,C.Adj z p)
    (hW : (insert w (Y∪Z)).card=9)
    (hWI : C.IsIndepSet ((insert w (Y∪Z) : Finset (Fin 21)) : Set (Fin 21)))
    (hWS : Disjoint (insert w (Y∪Z)) S) : False := by
  classical
  let W := insert w (Y∪Z)
  let A := S.filter (C.Adj x)
  let B := S.filter (C.Adj y)
  let D := S.filter (C.Adj z)
  have hg := hgate S hS hI
  have hwW : w∈W := mem_insert_self _ _
  have hxW : x∉W := fun h=>hWI h hwW hxw.ne hxw
  have hYW : Y⊆W := fun p hp=>mem_insert_of_mem (mem_union_left _ hp)
  have hZW : Z⊆W := fun p hp=>mem_insert_of_mem (mem_union_right _ hp)
  have hwo (p : Fin 21) (hp : p∈W) : p∉S := fun hs=>Finset.disjoint_left.mp hWS hp hs
  obtain ⟨u,hu⟩:=card_pos.mp (by omega : 0<Y.card)
  obtain ⟨v,hv⟩:=card_pos.mp (by omega : 0<Z.card)
  have hxu : x≠u := fun h=>hxW (h.symm ▸ hYW hu)
  have hxv : x≠v := fun h=>hxW (h.symm ▸ hZW hv)
  have hxb : branch C (univ\S) x := ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩,
    z,mem_sdiff.mpr ⟨mem_univ _,hz⟩,hyz,hxy,hxz⟩
  have hyb : branch C (univ\S) y := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,
    u,mem_sdiff.mpr ⟨mem_univ _,hwo _ (hYW hu)⟩,hxu,hxy.symm,hYy _ hu⟩
  have hzb : branch C (univ\S) z := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,
    v,mem_sdiff.mpr ⟨mem_univ _,hwo _ (hZW hv)⟩,hxv,hxz.symm,hZz _ hv⟩
  have hBD := end_attachment_four C ht S hS hg x y z hx hy hz hyz hxy hxz hxb hyb hzb
  have hBc : B.card=4 := hBD.1
  have hDc : D.card=4 := hBD.2
  have hxnY (p : Fin 21) (hp : p∈Y) : ¬C.Adj x p := by
    exact (C.isIndepSet_neighborSet_of_triangleFree ht y) hxy.symm (hYy p hp)
      (fun h=>hxW (h.symm ▸ hYW hp))
  have hxnZ (p : Fin 21) (hp : p∈Z) : ¬C.Adj x p := by
    exact (C.isIndepSet_neighborSet_of_triangleFree ht z) hxz.symm (hZz p hp)
      (fun h=>hxW (h.symm ▸ hZW hp))
  have hWx : (W.filter (C.Adj x)).card≤1 := by
    have hs : W.filter (C.Adj x)⊆{w} := by
      intro p hp
      obtain ⟨hpW,hxp⟩:=mem_filter.mp hp
      rcases mem_insert.mp hpW with rfl|hp
      · simp
      · rcases mem_union.mp hp with hp|hp
        · exact (hxnY p hp hxp).elim
        · exact (hxnZ p hp hxp).elim
    simpa using card_le_card hs
  have hBdis : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨haS,hay⟩:=mem_filter.mp ha
    have haz := (mem_filter.mp hb).2
    have haW : a∉W := fun h=>hwo a h haS
    have hxa : x≠a := fun h=>hx (h.symm ▸ haS)
    have hWa : (W.filter (C.Adj a)).card≤1 := by
      have hs : W.filter (C.Adj a)⊆{w} := by
        intro p hp
        obtain ⟨hpW,hap⟩:=mem_filter.mp hp
        rcases mem_insert.mp hpW with rfl|hp
        · simp
        · rcases mem_union.mp hp with hp|hp
          · exact ((C.isIndepSet_neighborSet_of_triangleFree ht y) hay (hYy p hp)
                (fun h=>haW (h.symm ▸ hYW hp)) hap).elim
          · exact ((C.isIndepSet_neighborSet_of_triangleFree ht z) haz (hZz p hp)
                (fun h=>haW (h.symm ▸ hZW hp)) hap).elim
      simpa using card_le_card hs
    exact hgate W hW hWI x a hxW haW hxa (Or.inl ⟨hWx.trans (by decide),hWa.trans (by decide)⟩)
  have hAB : Disjoint A B := adj_attach_disjoint C ht S x y hxy
  have hAD : Disjoint A D := adj_attach_disjoint C ht S x z hxz
  have hunion : B∪D⊆S\A := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun h=>Finset.disjoint_left.mp hAB h hp⟩
    · exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun h=>Finset.disjoint_left.mp hAD h hp⟩
  have hAc : A.card=1 := by
    have hh := card_le_card hunion
    rw [card_union_of_disjoint hBdis,hBc,hDc,card_sdiff_of_subset (filter_subset _ _),hS] at hh
    change 8≤9-A.card at hh
    have hn : 1≤A.card := nonempty_attachment C hα S hS hI x hx
    omega
  obtain ⟨a,ha⟩:=card_eq_one.mp hAc
  have haA : a∈A := by simp [ha]
  have haS := (mem_filter.mp haA).1
  have haB : a∉B := fun h=>Finset.disjoint_left.mp hAB haA h
  let S' := insert x (S.erase a)
  have hS' : S'.card=9 := by simp [S',show x∉S.erase a from fun h=>hx (erase_subset _ _ h),card_erase_of_mem haS,hS]
  have hI' : C.IsIndepSet (S' : Set (Fin 21)) := by
    intro b hb c hc hne hbc
    simp only [S',Finset.mem_coe,mem_insert] at hb hc
    rcases hb with rfl|hb <;> rcases hc with rfl|hc
    · exact hne rfl
    · have hca : c∈A := mem_filter.mpr ⟨(mem_erase.mp hc).2,hbc⟩
      exact (mem_erase.mp hc).1 (by simpa [ha] using hca)
    · have hba : b∈A := mem_filter.mpr ⟨(mem_erase.mp hb).2,hbc.symm⟩
      exact (mem_erase.mp hb).1 (by simpa [ha] using hba)
    · exact hI (mem_erase.mp hb).2 (mem_erase.mp hc).2 hne hbc
  have hnew (p : Fin 21) (hp : p∈Y) :
      S'.filter (C.Adj p)=(S\B).erase a := by
    have hpS := hwo p (hYW hp)
    have hpx : p≠x := fun h=>hxW (h ▸ hYW hp)
    have hp5 : 5≤(S.filter (C.Adj p)).card :=
      nonadj_low C S hg x p hx hpS hpx.symm (hxnY p hp) (by change A.card≤2; omega)
    have hpsub : S.filter (C.Adj p)⊆S\B := by
      intro u hu
      exact mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun hv=>Finset.disjoint_left.mp
        (adj_attach_disjoint C ht S y p (hYy p hp)) hv hu⟩
    have hpc : (S\B).card=5 := by
      rw [card_sdiff_of_subset (filter_subset _ _),hS]
      change 9-B.card=5
      omega
    have hpeq := eq_of_subset_of_card_le hpsub (hpc ▸ hp5)
    ext u
    constructor
    · intro hu
      obtain ⟨huS',hpu⟩:=mem_filter.mp hu
      rcases mem_insert.mp huS' with rfl|hu
      · exact (hxnY p hp hpu.symm).elim
      · have hh : u∈S.filter (C.Adj p) := mem_filter.mpr ⟨(mem_erase.mp hu).2,hpu⟩
        exact mem_erase.mpr ⟨(mem_erase.mp hu).1,hpeq ▸ hh⟩
    · intro hu
      obtain ⟨hua,huSB⟩:=mem_erase.mp hu
      have hpu := (mem_filter.mp (hpeq.symm ▸ huSB)).2
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hua,(mem_sdiff.mp huSB).1⟩),hpu⟩
  have hQ : ((S\B).erase a).card=4 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨haS,haB⟩),
      card_sdiff_of_subset (filter_subset _ _),hS]
    change 9-B.card-1=4
    omega
  obtain ⟨p,hp,q,hq,hpq⟩:=Finset.one_lt_card.mp (by omega : 1<Y.card)
  have hpn : p∉S' := by
    intro h
    rcases mem_insert.mp h with he|he
    · exact hxW (he ▸ hYW hp)
    · exact hwo p (hYW hp) (mem_erase.mp he).2
  have hqn : q∉S' := by
    intro h
    rcases mem_insert.mp h with he|he
    · exact hxW (he ▸ hYW hq)
    · exact hwo q (hYW hq) (mem_erase.mp he).2
  exact distinct_small_attachments C S' (hgate S' hS' hI') ht p q hpn hqn hpq
    (by rw [hnew p hp,hQ]) ((hnew p hp).trans (hnew q hq).symm)

end NineStarMatching
namespace NineMaxModel

def core (e : Fin 7) (i j : Fin 3) : Bool :=
  if i = j then false else
  e.val.testBit (if min i j = 0 then (max i j).val-1 else 2)

def eligible (e : Fin 7) (a b c : Fin 10) : Bool :=
  decide (a.val+b.val+c.val≤9) &&
  decide (2≤a.val+(if core e 0 1 then 1 else 0)+(if core e 0 2 then 1 else 0)) &&
  decide (2≤b.val+(if core e 0 1 then 1 else 0)+(if core e 1 2 then 1 else 0)) &&
  decide (2≤c.val+(if core e 0 2 then 1 else 0)+(if core e 1 2 then 1 else 0))

def edge (e : Fin 7) (a b c : Fin 10) (i j : Fin 12) : Bool :=
  if i=j then false else
  let u := (min i j).val
  let v := (max i j).val
  if v<3 then core e (Fin.ofNat 3 u) (Fin.ofNat 3 v)
  else if u=0 then decide (v<3+a.val)
  else if u=1 then decide (3+a.val≤v ∧ v<3+a.val+b.val)
  else if u=2 then decide (3+a.val+b.val≤v ∧ v<3+a.val+b.val+c.val)
  else
    let s := 3+a.val+b.val+c.val
    decide (s≤u ∧ s≤v ∧ (u-s)/2=(v-s)/2)

def decode (n : Nat) (i : Nat) : Fin 12 := Fin.ofNat 12 (n / 4 / 16^i % 16)

def mask (i j : Fin 11) : Bool :=
  (158495020111019088292975255562 : Nat).testBit ((min i j).val*11+(max i j).val)

def exceptional (e : Fin 7) (a b c : Fin 10) : Prop :=
  (e.val=3 ∧ a.val=1 ∧ b.val=4 ∧ c.val=4) ∨
  (e.val=5 ∧ a.val=4 ∧ b.val=1 ∧ c.val=4) ∨
  (e.val=6 ∧ a.val=4 ∧ b.val=4 ∧ c.val=1)

instance (e : Fin 7) (a b c : Fin 10) : Decidable (exceptional e a b c) := by unfold exceptional; infer_instance

def good (e : Fin 7) (a b c : Fin 10) (n : Nat) : Prop :=
  if n%4=0 then
    Function.Injective (fun i : Fin 11 => decode n i.val) ∧
    ∀ i j : Fin 11, edge e a b c (decode n i.val) (decode n j.val)=true → mask i j=true
  else if n%4=1 then
    Function.Injective (fun i : Fin 10 => decode n i.val) ∧
    ∀ i j : Fin 10, i≠j → edge e a b c (decode n i.val) (decode n j.val)=false
  else exceptional e a b c

instance (e : Fin 7) (a b c : Fin 10) (n : Nat) : Decidable (good e a b c n) := by unfold good; infer_instance

def row0_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49660032814404,20797532233884,49592182038684,51290907679936,0,0,0,0,0,0,20795397642324,49657952655444,32516327695520,0,0,0,0,0,0,0,49659026135124,37223760193700,0,0,0,0,0,0,0,0,41908892669120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check0_2 : ∀ b c : Fin 10, eligible 0 2 b c = true → good 0 2 b c (row0_2[(b.val*10+c.val)]!) := by decide
def row0_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23290074746244,49832589108384,23222223955104,0,0,0,0,0,0,0,49830454516824,23287994571864,0,0,0,0,0,0,0,0,23289068051544,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check0_3 : ∀ b c : Fin 10, eligible 0 3 b c = true → good 0 3 b c (row0_3[(b.val*10+c.val)]!) := by decide
def row0_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50118655348164,27843434506404,0,0,0,0,0,0,0,0,27841299914844,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check0_4 : ∀ b c : Fin 10, eligible 0 4 b c = true → good 0 4 b c (row0_4[(b.val*10+c.val)]!) := by decide
def row0_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32526536691204,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check0_5 : ∀ b c : Fin 10, eligible 0 5 b c = true → good 0 5 b c (row0_5[(b.val*10+c.val)]!) := by decide
def row1_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,51290986351944,16397750572164,51290773969044,41908527747136,51290995740736,51290995740736,0,0,0,0,16397750539344,51290722081944,25195555396760,51290995740736,51290995740736,0,0,0,0,0,51288587490384,27841834048640,50124619587740,51288919560256,0,0,0,0,0,0,32533987349000,50416828342400,32533507548320,0,0,0,0,0,0,0,50704584708680,37223762814080,0,0,0,0,0,0,0,0,41908491702920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1_1 : ∀ b c : Fin 10, eligible 1 1 b c = true → good 1 1 b c (row1_1[(b.val*10+c.val)]!) := by decide
def row1_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,20797863611784,49538863552644,20797647281304,51290995510276,51290995510276,0,0,0,0,0,49660032814404,20797532233884,49592182038684,51290994724876,0,0,0,0,0,0,20795397642324,49657952655444,32516327695520,0,0,0,0,0,0,0,49659026135124,37223760193700,0,0,0,0,0,0,0,0,41908892669120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1_2 : ∀ b c : Fin 10, eligible 1 2 b c = true → good 1 2 b c (row1_2[(b.val*10+c.val)]!) := by decide
def row1_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,49832987594184,23151729810564,49832767316124,51287845604356,0,0,0,0,0,0,23290074746244,49832589108384,23222223955104,0,0,0,0,0,0,0,49830454516824,23287994571864,0,0,0,0,0,0,0,0,23289068051544,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1_3 : ∀ b c : Fin 10, eligible 1 3 b c = true → good 1 3 b c (row1_3[(b.val*10+c.val)]!) := by decide
def row1_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,27843900100104,50124699328644,27843675874464,0,0,0,0,0,0,0,50118655348164,27843434506404,0,0,0,0,0,0,0,0,27841299914844,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1_4 : ∀ b c : Fin 10, eligible 1 4 b c = true → good 1 4 b c (row1_4[(b.val*10+c.val)]!) := by decide
def row1_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,50411407314504,32533587305604,0,0,0,0,0,0,0,0,32526536691204,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1_5 : ∀ b c : Fin 10, eligible 1 5 b c = true → good 1 5 b c (row1_5[(b.val*10+c.val)]!) := by decide
def row1_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,37217271991944,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1_6 : ∀ b c : Fin 10, eligible 1 6 b c = true → good 1 6 b c (row1_6[(b.val*10+c.val)]!) := by decide
def row2_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51290994986244,16397750539344,51290722081944,41914195859716,51290981882116,51290981882116,0,0,0,0,16396676616264,51288587490384,27841834048640,51288919560256,51288919560256,0,0,0,0,0,51289972593744,32526569889920,50416828342400,51289628742736,0,0,0,0,0,0,37217282614400,50704591414400,37223762814080,0,0,0,0,0,0,0,50997792663680,41908498655360,0,0,0,0,0,0,0,0,46599746153600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check2_1 : ∀ b c : Fin 10, eligible 2 1 b c = true → good 2 1 b c (row2_1[(b.val*10+c.val)]!) := by decide
def row2_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20797872246084,49660032814404,20797532233884,49592182038684,51290907679936,0,0,0,0,0,49537789596744,20795397642324,49657952655444,51289979410516,0,0,0,0,0,0,20796845906004,49659026135124,37223760193700,0,0,0,0,0,0,0,50997792771080,41908525764620,0,0,0,0,0,0,0,0,46599746276360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check2_2 : ∀ b c : Fin 10, eligible 2 2 b c = true → good 2 2 b c (row2_2[(b.val*10+c.val)]!) := by decide
def row2_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49832996228484,23290074746244,49832589108384,23222223955104,0,0,0,0,0,0,23150655854664,49830454516824,23287994571864,0,0,0,0,0,0,0,49831965940824,23289068051544,0,0,0,0,0,0,0,0,46597670095880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check2_3 : ∀ b c : Fin 10, eligible 2 3 b c = true → good 2 3 b c (row2_3[(b.val*10+c.val)]!) := by decide
def row2_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27843908734404,50118655348164,27843434506404,0,0,0,0,0,0,0,50123625372744,27841299914844,0,0,0,0,0,0,0,0,27842874499164,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check2_4 : ∀ b c : Fin 10, eligible 2 4 b c = true → good 2 4 b c (row2_4[(b.val*10+c.val)]!) := by decide
def row2_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50411415948804,32526536691204,0,0,0,0,0,0,0,0,32532513349704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check2_5 : ∀ b c : Fin 10, eligible 2 5 b c = true → good 2 5 b c (row2_5[(b.val*10+c.val)]!) := by decide
def row2_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37217280626244,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check2_6 : ∀ b c : Fin 10, eligible 2 6 b c = true → good 2 6 b c (row2_6[(b.val*10+c.val)]!) := by decide
def row3_0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,51290995740804,16397750341760,51288919560324,32534014513156,50704616312836,41908527747076,3205687234753,3205687234753,0,0,20797873277960,51288919543884,20795797066880,50708956204096,41913936940096,3205687234753,3205687234753,0,0,0,51287845604424,23151729580160,49830921296000,41907850939456,3205687234753,3205687234753,0,0,0,0,27843910290440,50124699098240,27841834048640,3205687234753,3205687234753,0,0,0,0,0,50411417766920,32533587075200,3205687234753,3205687234753,0,0,0,0,0,0,37217282706440,3205687234753,3205687234753,0,0,0,0,0,0,0,3205687234753,3205687234753,0,0,0,0,0,0,0,0,3205687234753,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_0 : ∀ b c : Fin 10, eligible 3 0 b c = true → good 3 0 b c (row3_0[(b.val*10+c.val)]!) := by decide
def row3_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,16399826752644,51290986351944,16397750572164,51290773969044,41908527747136,51290995740736,51290995740736,0,0,0,51290994986244,16397750539344,51290722081944,41908924895296,51290995740736,51290995740736,0,0,0,0,16396676616264,51288587490384,27841834048640,51288919560256,51288919560256,0,0,0,0,0,51289972593744,32526569889920,50416828342400,2,0,0,0,0,0,0,37217282614400,50704591414400,37223762814080,0,0,0,0,0,0,0,50997792663680,41908498655360,0,0,0,0,0,0,0,0,46599746153600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_1 : ∀ b c : Fin 10, eligible 3 1 b c = true → good 3 1 b c (row3_1[(b.val*10+c.val)]!) := by decide
def row3_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,49540939733124,20797863611784,49538863552644,20797647281304,51290995510276,51290995510276,0,0,0,0,20797872246084,49660032814404,20797532233884,49592182038684,51290994724876,0,0,0,0,0,49537789596744,20795397642324,49657952655444,51289979410516,0,0,0,0,0,0,20796845906004,49659026135124,37223760193700,0,0,0,0,0,0,0,50997792771080,41908525764620,0,0,0,0,0,0,0,0,46599746276360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_2 : ∀ b c : Fin 10, eligible 3 2 b c = true → good 3 2 b c (row3_2[(b.val*10+c.val)]!) := by decide
def row3_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,23153805991044,49832987594184,23151729810564,49832767316124,51287845604356,0,0,0,0,0,49832996228484,23290074746244,49832589108384,23222223955104,0,0,0,0,0,0,23150655854664,49830454516824,23287994571864,0,0,0,0,0,0,0,49831965940824,23289068051544,0,0,0,0,0,0,0,0,46597670095880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_3 : ∀ b c : Fin 10, eligible 3 3 b c = true → good 3 3 b c (row3_3[(b.val*10+c.val)]!) := by decide
def row3_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,50118219128964,27843900100104,50124699328644,27843675874464,0,0,0,0,0,0,27843908734404,50118655348164,27843434506404,0,0,0,0,0,0,0,50123625372744,27841299914844,0,0,0,0,0,0,0,0,27842874499164,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_4 : ∀ b c : Fin 10, eligible 3 4 b c = true → good 3 4 b c (row3_4[(b.val*10+c.val)]!) := by decide
def row3_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,32526037558404,50411407314504,32533587305604,0,0,0,0,0,0,0,50411415948804,32526536691204,0,0,0,0,0,0,0,0,32532513349704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_5 : ∀ b c : Fin 10, eligible 3 5 b c = true → good 3 5 b c (row3_5[(b.val*10+c.val)]!) := by decide
def row3_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,50704589678724,37217271991944,0,0,0,0,0,0,0,0,37217280626244,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_6 : ∀ b c : Fin 10, eligible 3 6 b c = true → good 3 6 b c (row3_6[(b.val*10+c.val)]!) := by decide
def row3_7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,41908496673924,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3_7 : ∀ b c : Fin 10, eligible 3 7 b c = true → good 3 7 b c (row3_7[(b.val*10+c.val)]!) := by decide
def row4_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,49540939733124,18617175201924,49538863552644,41914204494016,51290990516416,51290990516416,0,0,0,0,18617174971464,49540938455124,20797532233884,50107439734940,51290907679936,0,0,0,0,0,49537789596744,20795397642324,49652587960404,32516327695520,0,0,0,0,0,0,37224117245120,50704918320320,37223760193700,0,0,0,0,0,0,0,50997813122240,41908892669120,0,0,0,0,0,0,0,0,46599770805440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4_2 : ∀ b c : Fin 10, eligible 4 2 b c = true → good 4 2 b c (row4_2[(b.val*10+c.val)]!) := by decide
def row4_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,23153805991044,49825552899204,23151729810564,51287845604356,51287845604356,0,0,0,0,0,49825552668744,23153804450904,49832589108384,51287844818956,0,0,0,0,0,0,23150655854664,49830454516824,23281556151384,0,0,0,0,0,0,0,50995716590600,41907519131660,0,0,0,0,0,0,0,0,46597670095880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4_3 : ∀ b c : Fin 10, eligible 4 3 b c = true → good 4 3 b c (row4_3[(b.val*10+c.val)]!) := by decide
def row4_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,50118219128964,27835391926404,50124699328644,51288827367436,0,0,0,0,0,0,27835391695944,50118217326684,27843434506404,0,0,0,0,0,0,0,50123625372744,27841299914844,0,0,0,0,0,0,0,0,46598995693580,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4_4 : ∀ b c : Fin 10, eligible 4 4 b c = true → good 4 4 b c (row4_4[(b.val*10+c.val)]!) := by decide
def row4_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,32526037558404,50411388675204,32533587305604,0,0,0,0,0,0,0,50411388444744,32526035493984,0,0,0,0,0,0,0,0,32532513349704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4_5 : ∀ b c : Fin 10, eligible 4 5 b c = true → good 4 5 b c (row4_5[(b.val*10+c.val)]!) := by decide
def row4_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,50704589678724,37217249421444,0,0,0,0,0,0,0,0,37217249190984,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4_6 : ∀ b c : Fin 10, eligible 4 6 b c = true → good 4 6 b c (row4_6[(b.val*10+c.val)]!) := by decide
def row4_7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,41908496673924,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4_7 : ∀ b c : Fin 10, eligible 4 7 b c = true → good 4 7 b c (row4_7[(b.val*10+c.val)]!) := by decide
def row5_1 : Array Nat := #[0,51290995756104,16397750341764,51288919560324,32534014513216,50704616312896,41908527747136,3205687234757,3205687234757,0,0,16399826752644,49385175585924,16397750572164,51290702682260,41908527747136,51290995740736,51290995740736,0,0,0,49385175355464,16399825736784,51290722081944,25195555396760,51290995740736,51290995740736,0,0,0,0,16396676616264,51288587490384,27841834048640,50124619587740,51288919560256,0,0,0,0,0,50411417690240,32533987349000,50416828342400,32533507548320,0,0,0,0,0,0,37217282614400,50704584708680,37223762814080,0,0,0,0,0,0,0,50997792663680,41908491702920,0,0,0,0,0,0,0,0,46599746153600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_1 : ∀ b c : Fin 10, eligible 5 1 b c = true → good 5 1 b c (row5_1[(b.val*10+c.val)]!) := by decide
def row5_2 : Array Nat := #[0,20797873278024,49538863322244,20795797066884,50708956204036,41913936940036,3205687234757,3205687234757,0,0,0,49540939733124,18617175201924,49538863552644,41908924664836,51290995510276,51290995510276,0,0,0,0,18617174971464,49540938455124,20797532233884,50107439734940,51290994724876,0,0,0,0,0,49537789596744,20795397642324,49652587960404,32516327695520,0,0,0,0,0,0,37224117245120,50704918320320,37223760193700,0,0,0,0,0,0,0,50997813122240,41908892669120,0,0,0,0,0,0,0,0,46599770805440,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_2 : ∀ b c : Fin 10, eligible 5 2 b c = true → good 5 2 b c (row5_2[(b.val*10+c.val)]!) := by decide
def row5_3 : Array Nat := #[0,49832997522504,23151729580164,49830921296004,41907850939396,3205687234757,3205687234757,0,0,0,0,23153805991044,49825552899204,23151729810564,51287845604356,51287845604356,0,0,0,0,0,49825552668744,23153804450904,49832589108384,51287844818956,0,0,0,0,0,0,23150655854664,49830454516824,23281556151384,0,0,0,0,0,0,0,50995716590600,41907519131660,0,0,0,0,0,0,0,0,46597670095880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_3 : ∀ b c : Fin 10, eligible 5 3 b c = true → good 5 3 b c (row5_3[(b.val*10+c.val)]!) := by decide
def row5_4 : Array Nat := #[0,27843910290504,50124699098244,27841834048644,3205687234757,3205687234757,0,0,0,0,0,50118219128964,27835391926404,50124699328644,2,0,0,0,0,0,0,27835391695944,50118217326684,27843434506404,0,0,0,0,0,0,0,50123625372744,27841299914844,0,0,0,0,0,0,0,0,46598995693580,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_4 : ∀ b c : Fin 10, eligible 5 4 b c = true → good 5 4 b c (row5_4[(b.val*10+c.val)]!) := by decide
def row5_5 : Array Nat := #[0,50411417766984,32533587075204,3205687234757,3205687234757,0,0,0,0,0,0,32526037558404,50411388675204,32533587305604,0,0,0,0,0,0,0,50411388444744,32526035493984,0,0,0,0,0,0,0,0,32532513349704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_5 : ∀ b c : Fin 10, eligible 5 5 b c = true → good 5 5 b c (row5_5[(b.val*10+c.val)]!) := by decide
def row5_6 : Array Nat := #[0,37217282706504,3205687234757,3205687234757,0,0,0,0,0,0,0,50704589678724,37217249421444,0,0,0,0,0,0,0,0,37217249190984,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_6 : ∀ b c : Fin 10, eligible 5 6 b c = true → good 5 6 b c (row5_6[(b.val*10+c.val)]!) := by decide
def row5_7 : Array Nat := #[0,3205687234757,3205687234757,0,0,0,0,0,0,0,0,41908496673924,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_7 : ∀ b c : Fin 10, eligible 5 7 b c = true → good 5 7 b c (row5_7[(b.val*10+c.val)]!) := by decide
def row5_8 : Array Nat := #[0,3205687234757,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5_8 : ∀ b c : Fin 10, eligible 5 8 b c = true → good 5 8 b c (row5_8[(b.val*10+c.val)]!) := by decide
def row6_1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,51290995756164,16399826752644,49385175585924,16397750572164,50704616312896,41908527747136,51290995740736,51290995740736,0,0,16397750341704,49385175355464,16399825736784,51290722081944,41914195859716,51290981882116,51290981882116,0,0,0,51288919560264,16396676616264,51288587490384,27841834048640,51288919560256,51288919560256,0,0,0,0,32534014513280,50411417690240,32526569889920,50416828342400,51289628742736,0,0,0,0,0,50704616312960,37217282614400,50704591414400,37223762814080,0,0,0,0,0,0,41908527747200,50997792663680,41908498655360,0,0,0,0,0,0,0,3205687234761,46599746153600,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_1 : ∀ b c : Fin 10, eligible 6 1 b c = true → good 6 1 b c (row6_1[(b.val*10+c.val)]!) := by decide
def row6_2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,20797873278084,49540939733124,18617175201924,49538863552644,41914204494016,51290990516416,51290990516416,0,0,0,49538863322184,18617174971464,49540938455124,20797532233884,51290907679936,51290907679936,0,0,0,0,20795797066824,49537789596744,20795397642324,49652587960404,51289979410516,0,0,0,0,0,50708956204040,37217746701320,50704614576140,37223760193700,0,0,0,0,0,0,41913936940040,50997792771080,41908525764620,0,0,0,0,0,0,0,3205687234761,46599746276360,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_2 : ∀ b c : Fin 10, eligible 6 2 b c = true → good 6 2 b c (row6_2[(b.val*10+c.val)]!) := by decide
def row6_3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,49832997522564,23153805991044,49825552899204,23151729810564,51287845604356,51287845604356,0,0,0,0,23151729580104,49825552668744,23153804450904,49832589108384,51287844818956,0,0,0,0,0,49830921295944,23150655854664,49830454516824,23281556151384,0,0,0,0,0,0,41907850939400,50995716590600,41907519131660,0,0,0,0,0,0,0,3205687234761,46597670095880,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_3 : ∀ b c : Fin 10, eligible 6 3 b c = true → good 6 3 b c (row6_3[(b.val*10+c.val)]!) := by decide
def row6_4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,27843910290564,50118219128964,27835391926404,50124699328644,51288827367436,0,0,0,0,0,50124699098184,27835391695944,50118217326684,27843434506404,0,0,0,0,0,0,27841834048584,50123625372744,27841299914844,0,0,0,0,0,0,0,3205687234761,2,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_4 : ∀ b c : Fin 10, eligible 6 4 b c = true → good 6 4 b c (row6_4[(b.val*10+c.val)]!) := by decide
def row6_5 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,50411417767044,32526037558404,50411388675204,32533587305604,0,0,0,0,0,0,32533587075144,50411388444744,32526035493984,0,0,0,0,0,0,0,3205687234761,32532513349704,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_5 : ∀ b c : Fin 10, eligible 6 5 b c = true → good 6 5 b c (row6_5[(b.val*10+c.val)]!) := by decide
def row6_6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,37217282706564,50704589678724,37217249421444,0,0,0,0,0,0,0,3205687234761,37217249190984,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_6 : ∀ b c : Fin 10, eligible 6 6 b c = true → good 6 6 b c (row6_6[(b.val*10+c.val)]!) := by decide
def row6_7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,3205687234761,41908496673924,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_7 : ∀ b c : Fin 10, eligible 6 7 b c = true → good 6 7 b c (row6_7[(b.val*10+c.val)]!) := by decide
def row6_8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,3205687234761,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check6_8 : ∀ b c : Fin 10, eligible 6 8 b c = true → good 6 8 b c (row6_8[(b.val*10+c.val)]!) := by decide
theorem complete (e : Fin 7) (a b c : Fin 10) (h : eligible e a b c = true) :
    ∃ n, good e a b c n := by
  fin_cases e <;> fin_cases a

  · have hn : ∀ b c : Fin 10, eligible 0 0 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 0 1 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check0_2 b c h⟩
  · exact ⟨_, check0_3 b c h⟩
  · exact ⟨_, check0_4 b c h⟩
  · exact ⟨_, check0_5 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 0 6 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 0 7 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 0 8 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 0 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 1 0 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check1_1 b c h⟩
  · exact ⟨_, check1_2 b c h⟩
  · exact ⟨_, check1_3 b c h⟩
  · exact ⟨_, check1_4 b c h⟩
  · exact ⟨_, check1_5 b c h⟩
  · exact ⟨_, check1_6 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 1 7 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 1 8 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 1 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 2 0 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check2_1 b c h⟩
  · exact ⟨_, check2_2 b c h⟩
  · exact ⟨_, check2_3 b c h⟩
  · exact ⟨_, check2_4 b c h⟩
  · exact ⟨_, check2_5 b c h⟩
  · exact ⟨_, check2_6 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 2 7 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 2 8 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 2 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check3_0 b c h⟩
  · exact ⟨_, check3_1 b c h⟩
  · exact ⟨_, check3_2 b c h⟩
  · exact ⟨_, check3_3 b c h⟩
  · exact ⟨_, check3_4 b c h⟩
  · exact ⟨_, check3_5 b c h⟩
  · exact ⟨_, check3_6 b c h⟩
  · exact ⟨_, check3_7 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 3 8 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 3 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 4 0 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 4 1 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check4_2 b c h⟩
  · exact ⟨_, check4_3 b c h⟩
  · exact ⟨_, check4_4 b c h⟩
  · exact ⟨_, check4_5 b c h⟩
  · exact ⟨_, check4_6 b c h⟩
  · exact ⟨_, check4_7 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 4 8 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 4 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 5 0 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check5_1 b c h⟩
  · exact ⟨_, check5_2 b c h⟩
  · exact ⟨_, check5_3 b c h⟩
  · exact ⟨_, check5_4 b c h⟩
  · exact ⟨_, check5_5 b c h⟩
  · exact ⟨_, check5_6 b c h⟩
  · exact ⟨_, check5_7 b c h⟩
  · exact ⟨_, check5_8 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 5 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · have hn : ∀ b c : Fin 10, eligible 6 0 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
  · exact ⟨_, check6_1 b c h⟩
  · exact ⟨_, check6_2 b c h⟩
  · exact ⟨_, check6_3 b c h⟩
  · exact ⟨_, check6_4 b c h⟩
  · exact ⟨_, check6_5 b c h⟩
  · exact ⟨_, check6_6 b c h⟩
  · exact ⟨_, check6_7 b c h⟩
  · exact ⟨_, check6_8 b c h⟩
  · have hn : ∀ b c : Fin 10, eligible 6 9 b c = false := by decide
    exact Bool.noConfusion ((hn b c).symm.trans h)
end NineMaxModel
namespace NineMaxPartition
open NineStarMatching

theorem partition (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (x : Fin 3 ↪ Fin 21)
    (hx : ∀ i, x i∈T)
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 3 => U.filter (C.Adj (x i))
    let R := U\(L 0∪L 1∪L 2)
    (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
    (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 3 => U.filter (C.Adj (x i))
  let R := U\(L 0∪L 1∪L 2)
  have hU (w : Fin 21) (hw : w∈U) : w∈T ∧ ∀ i, w≠x i := by
    refine ⟨(mem_sdiff.mp hw).1,?_⟩
    intro i h
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hL (i : Fin 3) (w : Fin 21) (hw : w∈L i) :
      w∈U ∧ C.Adj (x i) w := mem_filter.mp hw
  change (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
    (∀ w∈L 0∪L 1∪L 2, ∀ v∈U, ¬C.Adj w v) ∧
    (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have hw := hU w (hL i w hwi).1
    exact (x.injective.ne hij) (no_branch C T w (x i) (x j) (hn w hw.1 hw.2)
      (hx i) (hx j) (hL i w hwi).2.symm (hL j w hwj).2.symm)
  · intro w hw v hv hadj
    have hex : ∃ i : Fin 3, w∈L i := by
      rcases mem_union.mp hw with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨i,hi⟩:=hex
    have hh := hU w (hL i w hi).1
    exact (hU v hv).2 i (no_branch C T w v (x i) (hn w hh.1 hh.2)
      (hU v hv).1 (hx i) hadj (hL i w hi).2.symm)
  · intro w hw i hadj
    have hh : w∈L i := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,hadj⟩
    apply (mem_sdiff.mp hw).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hh)
    · exact mem_union_left _ (mem_union_right _ hh)
    · exact mem_union_right _ hh
  · intro w y z hw hy hz hwy hwz
    have hh := hU w (mem_sdiff.mp hw).1
    exact no_branch C T w y z (hn w hh.1 hh.2)
      (hU y (mem_sdiff.mp hy).1).1 (hU z (mem_sdiff.mp hz).1).1 hwy hwz

end NineMaxPartition
namespace NineMaxModel

theorem transport (C : SimpleGraph (Fin 21))
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (e : Fin 7) (a b c : Fin 10) (he : eligible e a b c=true)
    (g : Fin 12 ↪ Fin 21)
    (hsound : ∀ i j, C.Adj (g i) (g j) → edge e a b c i j=true)
    (hex : exceptional e a b c → False) :
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  obtain ⟨n,hn⟩:=complete e a b c he
  unfold good at hn
  split at hn
  · obtain ⟨hi,ha⟩:=hn
    let f (i : Fin 11) := g (decode n i.val)
    have hf : Function.Injective f := g.injective.comp hi
    refine ⟨⟨⟨f,?_⟩,hf⟩⟩
    intro i j hij
    refine (compl_adj C _ _).mpr ⟨fun hh=>hij.1 (hf hh),?_⟩
    intro hadj
    have h := ha i j (hsound _ _ hadj)
    exact Bool.noConfusion (hij.2.symm.trans h)
  · split at hn
    · obtain ⟨hi,ha⟩:=hn
      let f : Fin 10 ↪ Fin 21 := ⟨fun i=>g (decode n i.val),g.injective.comp hi⟩
      let S := univ.map f
      have hc : S.card=10 := by simp [S]
      have hind : C.IsIndepSet (S : Set (Fin 21)) := by
        intro p hp q hq hne hadj
        obtain ⟨i,hi,hi'⟩:=mem_map.mp (show p∈S from hp)
        obtain ⟨j,hj,hj'⟩:=mem_map.mp (show q∈S from hq)
        subst p
        subst q
        exact Bool.noConfusion ((ha i j (fun hh=>hne (congrArg f hh))).symm.trans (hsound _ _ hadj))
      have hh:=hα S hind
      omega
    · exact (hex hn).elim

end NineMaxModel
namespace NineMaxModel
open NineStarMatching

/-- From exactly three exterior branches, choose the three labelled centres. -/
theorem choose_centres (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21))
    (h : (T.filter (branch C T)).card=3) :
    ∃ x : Fin 3 ↪ Fin 21,
      (∀ i, x i∈T ∧ branch C T (x i)) ∧
      ∀ w∈T, (∀ i,w≠x i) → ¬branch C T w := by
  classical
  let B := T.filter (branch C T)
  let E : Fin 3 ≃ B := (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe]; exact h.symm))
  let x : Fin 3 ↪ Fin 21 := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨x,?_,?_⟩
  · intro i
    exact mem_filter.mp (E i).property
  · intro w hw hne hb
    let v : B := ⟨w,mem_filter.mpr ⟨hw,hb⟩⟩
    have he := E.apply_symm_apply v
    exact hne (E.symm v) (congrArg Subtype.val he.symm)

theorem centre_code (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (x : Fin 3 ↪ Fin 21) :
    ∃ e : Fin 7, ∀ i j : Fin 3, core e i j=true ↔ C.Adj (x i) (x j) := by
  classical
  have hcode (a b c : Bool) (h : ¬(a=true ∧ b=true ∧ c=true)) :
      ∃ e : Fin 7, core e 0 1=a ∧ core e 0 2=b ∧ core e 1 2=c := by decide +revert
  have hn : ¬(decide (C.Adj (x 0) (x 1))=true ∧
      decide (C.Adj (x 0) (x 2))=true ∧ decide (C.Adj (x 1) (x 2))=true) := by
    rintro ⟨a,b,c⟩
    exact (C.isIndepSet_neighborSet_of_triangleFree ht (x 0))
      (of_decide_eq_true a) (of_decide_eq_true b) (x.injective.ne (by decide)) (of_decide_eq_true c)
  obtain ⟨e,h01,h02,h12⟩ := hcode _ _ _ hn
  refine ⟨e,?_⟩
  intro i j
  have hs : ∀ e : Fin 7, ∀ i j : Fin 3, core e i j=core e j i := by decide
  have h0 : ∀ e : Fin 7, ∀ i : Fin 3, core e i i=false := by decide
  fin_cases i <;> fin_cases j <;> simp only [id_eq]
  · simp [h0]
  · change core e 0 1=true ↔ C.Adj (x 0) (x 1)
    rw [h01]; simp
  · change core e 0 2=true ↔ C.Adj (x 0) (x 2)
    rw [h02]; simp
  · change core e 1 0=true ↔ C.Adj (x 1) (x 0)
    rw [hs e 1 0,h01]; simp [adj_comm]
  · simp [h0]
  · change core e 1 2=true ↔ C.Adj (x 1) (x 2)
    rw [h12]; simp
  · change core e 2 0=true ↔ C.Adj (x 2) (x 0)
    rw [hs e 2 0,h02]; simp [adj_comm]
  · change core e 2 1=true ↔ C.Adj (x 2) (x 1)
    rw [hs e 2 1,h12]; simp [adj_comm]
  · simp [h0]

end NineMaxModel
namespace NineMaxModel
open NineStarMatching

set_option maxHeartbeats 1000000 in
theorem indexed (C : SimpleGraph (Fin 21)) (T : Finset (Fin 21)) (hT : T.card=12)
    (x : Fin 3 ↪ Fin 21) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 7) (hc : ∀ i j : Fin 3, core e i j=true ↔ C.Adj (x i) (x j)) :
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 3 => U.filter (C.Adj (x i))
    ∃ a b c : Fin 10, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧
        eligible e a b c=true ∧
        ∃ g : Fin 12 ↪ Fin 21, ∀ i j, C.Adj (g i) (g j) → edge e a b c i j=true := by
  classical
  dsimp
  let B := univ.image x
  let U := T\B
  let L := fun i : Fin 3 => U.filter (C.Adj (x i))
  let V := L 0∪L 1∪L 2
  let R := U\V
  obtain ⟨hdis,hleaf,hres,hm⟩ := NineMaxPartition.partition C T x (fun i=>(hx i).1) hn
  change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
  change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
  change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
  change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
  have hB : B.card=3 := by simp [B,card_image_of_injective _ x.injective]
  have hBT : B⊆T := by
    intro u hu
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    exact (hx i).1
  have hU : U.card=9 := by rw [card_sdiff_of_subset hBT,hB,hT]
  have hLU (i : Fin 3) : L i⊆U := filter_subset _ _
  have hVU : V⊆U := union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)
  have hV : V.card=(L 0).card+(L 1).card+(L 2).card := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
      card_union_of_disjoint (hdis 0 1 (by decide))]
  have hR : R.card=9-V.card := by rw [card_sdiff_of_subset hVU,hU]
  have hsum : (L 0).card+(L 1).card+(L 2).card ≤ 9 := by
    have h:=card_le_card hVU
    omega
  let a : Fin 10 := ⟨(L 0).card,by omega⟩
  let b : Fin 10 := ⟨(L 1).card,by omega⟩
  let c : Fin 10 := ⟨(L 2).card,by omega⟩
  have hdeg (i : Fin 3) :
      2 ≤ (L i).card+((univ : Finset (Fin 3)).filter (fun j=>core e i j=true)).card := by
    let D := (univ : Finset (Fin 3)).filter (fun j=>core e i j=true)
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
  have hcard : ∀ e : Fin 7,
      ((univ : Finset (Fin 3)).filter (fun j=>core e 0 j=true)).card=
        (if core e 0 1 then 1 else 0)+(if core e 0 2 then 1 else 0) ∧
      ((univ : Finset (Fin 3)).filter (fun j=>core e 1 j=true)).card=
        (if core e 0 1 then 1 else 0)+(if core e 1 2 then 1 else 0) ∧
      ((univ : Finset (Fin 3)).filter (fun j=>core e 2 j=true)).card=
        (if core e 0 2 then 1 else 0)+(if core e 1 2 then 1 else 0) := by decide
  have h0:=hdeg 0
  have h1:=hdeg 1
  have h2:=hdeg 2
  rw [(hcard e).1,←Nat.add_assoc] at h0
  rw [(hcard e).2.1,←Nat.add_assoc] at h1
  rw [(hcard e).2.2,←Nat.add_assoc] at h2
  have hel : eligible e a b c=true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨hsum,h0⟩,h1⟩,h2⟩
  obtain ⟨r,hrn,hr,hord⟩:=ExteriorMatchingSimple.pair_order C R hm
  have hrl : r.length=R.card := by rw [←List.toFinset_card_of_nodup hrn,hr]
  have hrmem (u : Fin 21) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
  have hbmem (u : Fin 21) : u∈B ↔ ∃ i : Fin 3, x i=u := by simp [B]
  have hUB (u : Fin 21) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
  have hLR (i : Fin 3) (u : Fin 21) (hu : u∈L i) : u∉R := by
    intro h
    apply (mem_sdiff.mp h).2
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ hu)
    · exact mem_union_left _ (mem_union_right _ hu)
    · exact mem_union_right _ hu
  let p := [x 0,x 1,x 2]
  let p0 := p++(L 0).toList
  let p1 := p0++(L 1).toList
  let p2 := p1++(L 2).toList
  let l := p2++r
  have hp : p.length=3 := rfl
  have hp0 : p0.length=3+a.val := by simp [p0,hp,a]
  have hp1 : p1.length=3+a.val+b.val := by simp [p1,hp0,b]
  have hp2 : p2.length=3+a.val+b.val+c.val := by simp [p2,hp1,c]
  have hl : l.length=12 := by
    simp only [l,List.length_append,hp2,hrl,hR,hV,a,b,c]
    omega
  have hpn : p.Nodup := by
    simp [p,x.injective.ne (show (0:Fin 3)≠1 by decide),
      x.injective.ne (show (0:Fin 3)≠2 by decide),x.injective.ne (show (1:Fin 3)≠2 by decide)]
  have hpmem (u : Fin 21) (hu : u∈p) : u∈B := by
    simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl  <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have pL (i : Fin 3) (u : Fin 21) (hu : u∈p) (v : Fin 21) (hv : v∈(L i).toList) : u≠v := by
    intro h
    exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
  have LL (i j : Fin 3) (hne : i≠j) (u : Fin 21) (hu : u∈(L i).toList)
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
  have hln : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hp2n,hrn,?_⟩
    intro u hu v hv he
    have hvr: v∈R := (hrmem v).mp hv
    subst v
    rcases List.mem_append.mp hu with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
        · exact hLR 0 u (mem_toList.mp h) hvr
      · exact hLR 1 u (mem_toList.mp h) hvr
    · exact hLR 2 u (mem_toList.mp h) hvr
  let g : Fin 12 ↪ Fin 21 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
  have g0 (i : Fin 12) (hi : i.val < 3) : g i=x ⟨i.val,hi⟩ := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_left (show i.val < p.length by omega)]
    interval_cases hv : i.val  <;> simp [p,hv]
  have gL0 (i : Fin 12) (h0 : 3 ≤ i.val) (h1 : i.val < 3+a.val) : g i∈L 0 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_left (show i.val < p0.length by omega),
      List.getElem_append_right (show p.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL1 (i : Fin 12) (h0 : 3+a.val ≤ i.val) (h1 : i.val < 3+a.val+b.val) : g i∈L 1 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_left (show i.val < p1.length by omega),
      List.getElem_append_right (show p0.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have gL2 (i : Fin 12) (h0 : 3+a.val+b.val ≤ i.val) (h1 : i.val < 3+a.val+b.val+c.val) : g i∈L 2 := by
    change l[i.val]'(by omega)∈_
    rw [List.getElem_append_left (show i.val < p2.length by omega),
      List.getElem_append_right (show p1.length ≤ i.val by omega)]
    exact mem_toList.mp (List.getElem_mem _)
  have hsuml : l.length=p2.length+r.length := List.length_append
  have hrl' : r.length=12-(3+a.val+b.val+c.val) := by omega
  have gR (i : Fin 12) (h0 : 3+a.val+b.val+c.val ≤ i.val) :
      g i=r[i.val-(3+a.val+b.val+c.val)]'(by omega) := by
    change l[i.val]'(by omega)=_
    rw [List.getElem_append_right (show p2.length ≤ i.val by omega)]
    congr 1
    omega
  have gRm (i : Fin 12) (h0 : 3+a.val+b.val+c.val ≤ i.val) : g i∈R := by
    rw [gR i h0]
    exact (hrmem _).mp (List.getElem_mem _)
  have gU (i : Fin 12) (hi : 3 ≤ i.val) : g i∈U := by
    by_cases h0 : i.val < 3+a.val
    · exact hLU _ (gL0 i hi h0)
    by_cases h1 : i.val < 3+a.val+b.val
    · exact hLU _ (gL1 i (by omega) h1)
    by_cases h2 : i.val < 3+a.val+b.val+c.val
    · exact hLU _ (gL2 i (by omega) h2)
    exact (mem_sdiff.mp (gRm i (by omega))).1
  refine ⟨a,b,c,rfl,rfl,rfl,hel,g,?_⟩
  have symm : ∀ i j : Fin 12, edge e a b c i j=edge e a b c j i := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp only [edge,if_neg h,if_neg (Ne.symm h)]
      rw [min_comm j i,max_comm j i]
  suffices hh : ∀ i j : Fin 12, i < j → C.Adj (g i) (g j) → edge e a b c i j=true by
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
  by_cases hj : j.val < 3
  · rw [if_pos hj]
    have hi : i.val < 3 := by omega
    rw [g0 i hi,g0 j hj] at ha
    have hfi : Fin.ofNat 3 i.val = (⟨i.val,hi⟩ : Fin 3) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
    have hfj : Fin.ofNat 3 j.val = (⟨j.val,hj⟩ : Fin 3) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
    rw [hfi,hfj]
    exact (hc _ _).mpr ha
  rw [if_neg hj]
  by_cases hi : i.val < 3
  · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
    have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
    have f0 (k : Fin 3) (h : g j∈L k) (u : Fin 3) (hu : g j∈L u) : k=u := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis k u hne) h hu
    by_cases h0 : j.val < 3+a.val
    · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
      have eq0 := congrArg Fin.val he
      change i.val=0 at eq0
      simp [eq0,h0]
    by_cases h1 : j.val < 3+a.val+b.val
    · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
      have eq1 := congrArg Fin.val he
      change i.val=1 at eq1
      simp [eq1,h0,h1]
      omega
    by_cases h2 : j.val < 3+a.val+b.val+c.val
    · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
      have eq2 := congrArg Fin.val he
      change i.val=2 at eq2
      simp [eq2,h0,h1,h2]
      omega
    · exact (hres _ (gRm j (by omega)) _ had).elim
  have hji : 3 ≤ j.val := by omega
  have hi3 : 3 ≤ i.val := by omega
  have hiR : 3+a.val+b.val+c.val ≤ i.val := by
    by_contra hh
    by_cases u : i.val < 3+a.val
    · exact hleaf _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 u))) _ (gU j hji) ha
    by_cases v : i.val < 3+a.val+b.val
    · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) v))) _ (gU j hji) ha
    exact hleaf _ (mem_union_right _ (gL2 i (by omega) (by omega))) _ (gU j hji) ha
  have hjR : 3+a.val+b.val+c.val ≤ j.val := by omega
  have ha' := ha
  rw [gR i hiR,gR j hjR] at ha'
  have hpair := hord _ _ _ _ ha' 
  simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,hiR,hjR,hpair]

end NineMaxModel
namespace NineMaxModel
open NineStarMatching

theorem exception_orientation (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (x : Fin 3 ↪ Fin 21)
    (hx : ∀ i, x i∈(univ : Finset (Fin 21))\S)
    (hn : ∀ w∈(univ : Finset (Fin 21))\S, (∀ i,w≠x i) → ¬branch C ((univ : Finset (Fin 21))\S) w)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hxy : C.Adj (x i) (x j)) (hxz : C.Adj (x i) (x k))
    (hi : ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x i))).card=1)
    (hj : ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x j))).card=4)
    (hk : ((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x k))).card=4) : False := by
  classical
  let T := (univ : Finset (Fin 21))\S
  let B := univ.image x
  let U := T\B
  let L := fun t : Fin 3 => U.filter (C.Adj (x t))
  let V := L 0∪L 1∪L 2
  obtain ⟨hd,hl,_,_⟩:=NineMaxPartition.partition C T x hx hn
  change (∀ a b : Fin 3,a≠b → Disjoint (L a) (L b)) at hd
  change (∀ w∈V,∀ v∈U,¬C.Adj w v) at hl
  change (L i).card=1 at hi
  change (L j).card=4 at hj
  change (L k).card=4 at hk
  obtain ⟨w,hw⟩:=card_pos.mp (by omega : 0<(L i).card)
  let W := insert w (L j∪L k)
  have hWc : W.card=9 := by
    rw [card_insert_of_notMem (by
      intro h
      rcases mem_union.mp h with h|h
      · exact Finset.disjoint_left.mp (hd i j hij) hw h
      · exact Finset.disjoint_left.mp (hd i k hik) hw h),
      card_union_of_disjoint (hd j k hjk),hj,hk]
  have hLV (t : Fin 3) : L t⊆V := by
    fin_cases t
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  have hLU (t : Fin 3) : L t⊆U := filter_subset _ _
  have hWV : W⊆V := by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact hLV i hw
    · exact union_subset (hLV j) (hLV k) h
  have hWU : W⊆U := by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact hLU i hw
    · exact union_subset (hLU j) (hLU k) h
  have hWI : C.IsIndepSet (W : Set (Fin 21)) := by
    intro u hu v hv hne ha
    exact hl u (hWV hu) v (hWU hv) ha
  have hWS : Disjoint W S := by
    apply Finset.disjoint_left.mpr
    intro u hu hs
    exact (mem_sdiff.mp (mem_sdiff.mp (hWU hu)).1).2 hs
  have hxn (t : Fin 3) : x t∉S := (mem_sdiff.mp (hx t)).2
  exact exceptional_path_leaves_impossible C ht hα hgate S hS hI (x i) (x j) (x k) w
    (hxn i) (hxn j) (hxn k) (x.injective.ne hjk) hxy hxz (mem_filter.mp hw).2
    (L j) (L k) hj hk (fun p hp=>(mem_filter.mp hp).2) (fun p hp=>(mem_filter.mp hp).2) hWc hWI hWS

theorem exception_elim (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (x : Fin 3 ↪ Fin 21)
    (hx : ∀ i, x i∈(univ : Finset (Fin 21))\S)
    (hn : ∀ w∈(univ : Finset (Fin 21))\S, (∀ i,w≠x i) → ¬branch C ((univ : Finset (Fin 21))\S) w)
    (e : Fin 7) (hc : ∀ i j : Fin 3, core e i j=true ↔ C.Adj (x i) (x j))
    (a b c : Fin 10)
    (ha : a.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 0))).card)
    (hb : b.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 1))).card)
    (hd : c.val=((((univ : Finset (Fin 21))\S)\univ.image x).filter (C.Adj (x 2))).card)
    (he : exceptional e a b c) : False := by
  rcases he with ⟨he,ha',hb',hc'⟩|⟨he,ha',hb',hc'⟩|⟨he,ha',hb',hc'⟩
  · have h : e=3 := Fin.ext he
    subst e
    exact exception_orientation C ht hα hgate S hS hI x hx hn 0 1 2
      (by decide) (by decide) (by decide) ((hc 0 1).mp rfl) ((hc 0 2).mp rfl)
      (ha.symm.trans ha') (hb.symm.trans hb') (hd.symm.trans hc')
  · have h : e=5 := Fin.ext he
    subst e
    exact exception_orientation C ht hα hgate S hS hI x hx hn 1 0 2
      (by decide) (by decide) (by decide) ((hc 1 0).mp rfl) ((hc 1 2).mp rfl)
      (hb.symm.trans hb') (ha.symm.trans ha') (hd.symm.trans hc')
  · have h : e=6 := Fin.ext he
    subst e
    exact exception_orientation C ht hα hgate S hS hI x hx hn 2 0 1
      (by decide) (by decide) (by decide) ((hc 2 0).mp rfl) ((hc 2 1).mp rfl)
      (hd.symm.trans hc') (ha.symm.trans ha') (hb.symm.trans hb')

theorem three_branches (C : SimpleGraph (Fin 21)) (ht : C.CliqueFree 3)
    (hα : ∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card≤9)
    (hgate : allNoGate C) (S : Finset (Fin 21)) (hS : S.card=9) (hI : C.IsIndepSet (S : Set (Fin 21)))
    (hB : (((univ : Finset (Fin 21))\S).filter (branch C ((univ : Finset (Fin 21))\S))).card=3) :
    TwoAttachment.target ⊑ Cᶜ := by
  classical
  let T := (univ : Finset (Fin 21))\S
  have hT : T.card=12 := by simp [T,card_sdiff_of_subset (subset_univ _),hS]
  obtain ⟨x,hx,hn⟩:=choose_centres C T hB
  obtain ⟨e,hc⟩:=centre_code C ht x
  obtain ⟨a,b,c,ha,hb,hd,hel,g,hs⟩:=indexed C T hT x hx hn e hc
  exact transport C hα e a b c hel g hs
    (exception_elim C ht hα hgate S hS hI x (fun i=>(hx i).1) hn e hc a b c ha hb hd)

end NineMaxModel

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro C ht hd ha he hdeg hgate hmin hthree
  obtain ⟨S,hS,hI,hB⟩ := hthree
  have hall : NineStarMatching.allNoGate C := by
    intro S hS hI a b ha hb hab hg
    apply hgate S a b hS hI ha hb hab
    unfold TwoAttachment.graphGate TwoAttachment.gate at hg
    simpa only [decide_eq_false_iff_not] using hg
  apply NineMaxModel.three_branches C ht ha hall S hS hI
  let T := (univ : Finset (Fin 21))\S
  have hEq : T.filter (NineStarMatching.branch C T) =
      T.filter (fun a=>2≤(T.filter (C.Adj a)).card) := by
    rw [←OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.branch_count_eq]
    ext v
    simp [NineStarMatching.branch]
  change (T.filter (NineStarMatching.branch C T)).card=3
  rw [hEq]
  exact hB

