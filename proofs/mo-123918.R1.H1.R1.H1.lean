import OMAReductions.R_mo_123918_R1_H1_R1
import Mathlib

/- Credit: Astra 6.3 Medium.
   Source: https://mathoverflow.net/questions/123918
   The no-palette case is impossible. In any 4-regular graph a maximum cut
   leaves internal degree at most two. Cover all internal edges by one
   permutation and use two disjoint five-color palettes across the cut.

   The permutation proof applies Hall to vertices and incident edges,
   with dummy choices for vertices of degree below two. Each real edge
   gets a distinct initial vertex, including every degree-two vertex.
   The opposite endpoints are consequently also distinct. -/

open Finset SimpleGraph
open scoped Classical
section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma selectEdges (I : V → Finset E)
    (h : ∀ x, (I x).card ≤ 2)
    (p : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2) :
    ∃ u : E → V, Function.Injective u ∧ (∀ e, e ∈ I (u e)) ∧
      ∀ x, (I x).card = 2 → ∃ e, u e = x := by
  have count (S : Finset V) : ∑ v ∈ S, (I v).card =
      ∑ e ∈ S.biUnion I, (S.filter (fun v => e ∈ I v)).card := by
    conv_rhs => simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [sum_ite_mem,inter_eq_right.mpr (show I v ⊆ S.biUnion I from
      fun _ he => mem_biUnion.mpr ⟨v,hv,he⟩),sum_const,smul_eq_mul,mul_one]
  have upp (S : Finset V) : ∑ v ∈ S, (I v).card ≤ (S.biUnion I).card * 2 := by
    rw [count,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun e _ => (card_le_card (filter_subset_filter _ (subset_univ S))).trans (p e).le
  have total : ∑ v, (I v).card = Fintype.card E * 2 := by
    have exhaust : univ.biUnion I = univ := by
      refine eq_univ_of_forall fun e => ?_
      obtain ⟨x,hx⟩ := card_pos.mp ((by decide : 0 < 2).trans_eq (p e).symm)
      exact mem_biUnion.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2⟩
    rw [count,exhaust]
    simp only [p,sum_const,smul_eq_mul,card_univ]
  have top (S : Finset V) : ∑ v ∈ S, (I v).card ≤ S.card*2 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun v _ => h v
  have ev : Fintype.card E ≤ Fintype.card V := by
    have t := top univ
    rw [card_univ,total] at t
    omega
  let n := Fintype.card V - Fintype.card E
  let a : E ↪ E ⊕ Fin n := Function.Embedding.inl
  let b : Fin n ↪ E ⊕ Fin n := Function.Embedding.inr
  let T (x : V) := (I x).map a ∪ (if (I x).card = 2 then ∅ else univ.map b)
  have hall (S : Finset V) : S.card ≤ (S.biUnion T).card := by
    have sub : (S.biUnion I).map a ⊆ S.biUnion T := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := mem_map.mp hz
      obtain ⟨x,hx,he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨x,hx,mem_union_left _ (mem_map.mpr ⟨e,he,rfl⟩)⟩
    have d := upp S
    by_cases full : ∀ v ∈ S, (I v).card = 2
    · rw [sum_congr rfl full,sum_const,smul_eq_mul] at d
      have z := card_le_card sub
      rw [card_map] at z
      omega
    push Not at full
    obtain ⟨x,hx,ne⟩ := full
    have extra : univ.map b ⊆ S.biUnion T := by
      intro z hz
      exact mem_biUnion.mpr ⟨x,hx,mem_union_right _ (by rwa [if_neg ne])⟩
    have dis : Disjoint ((S.biUnion I).map a) (univ.map b) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨e,_,rfl⟩ := mem_map.mp hz
      obtain ⟨i,_,eq⟩ := mem_map.mp hz'
      exact Sum.inr_ne_inl eq
    have z := card_le_card (union_subset sub extra)
    rw [card_union_of_disjoint dis,card_map,card_map,card_univ,Fintype.card_fin] at z
    have tc := top Sᶜ
    rw [card_compl] at tc
    have st := sum_add_sum_compl S (fun v => (I v).card)
    rw [total] at st
    unfold n at z
    have sc := card_le_univ S
    omega
  obtain ⟨f,hf,ft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [Fintype.card_sum,Fintype.card_fin]; unfold n; omega⟩
  let σ := Equiv.ofBijective f bij
  refine ⟨fun e => σ.symm (a e), σ.symm.injective.comp a.injective,fun e => ?_,fun x hx => ?_⟩
  · have t := ft (σ.symm (a e))
    change σ _ ∈ _ at t
    rw [Equiv.apply_symm_apply] at t
    rcases mem_union.mp t with good|no
    · simpa using good
    split at no
    · simp at no
    obtain ⟨i,_,eq⟩ := mem_map.mp no
    exact False.elim (Sum.inr_ne_inl eq)
  · have t := ft x
    simp only [T,hx,if_true,union_empty] at t
    obtain ⟨e,_,eq⟩ := mem_map.mp t
    exact ⟨e,σ.symm_apply_eq.mpr eq⟩
end
section
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma edgePerm (E : Finset (Sym2 V)) (nd : ∀ e ∈ E, ¬e.IsDiag)
    (bound : ∀ x, (E.filter (x ∈ ·)).card ≤ 2) :
    ∃ σ : Equiv.Perm V, ∀ x y, s(x,y) ∈ E → σ x = y ∨ σ y = x := by
  let I (x : V) := (univ : Finset E).filter fun e => x ∈ e.val
  have h (x : V) : (I x).card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (bound x)
    intro e he
    exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  have p (e : E) : (univ.filter fun v => e ∈ I v).card = 2 := by
    have eq : (univ.filter fun v => e ∈ I v) = e.val.toFinset := by ext v; simp [I]
    rw [eq]; exact Sym2.card_toFinset_of_not_isDiag e.val (nd _ e.property)
  obtain ⟨u,hu,iu,cov⟩ := selectEdges I h p
  have inU (e : E) : u e ∈ e.val := (mem_filter.mp (iu e)).2
  let w (e : E) := Sym2.Mem.other (inU e)
  have edge (e : E) : s(u e,w e) = e.val := Sym2.other_spec (inU e)
  have iw (e : E) : e ∈ I (w e) :=
    mem_filter.mpr ⟨mem_univ _,by rw [← edge e]; simp⟩
  have ne (e : E) : w e ≠ u e := Sym2.other_ne (nd _ e.property) (inU e)
  have hw : Function.Injective w := by
    intro a b same
    by_contra ab
    have sub : ({a,b} : Finset E) ⊆ I (w a) :=
      insert_subset (iw a) (singleton_subset_iff.mpr (by rw [same]; exact iw b))
    have eq := eq_of_subset_of_card_le sub ((h (w a)).trans (card_pair_eq_two_iff.mpr ab).ge)
    obtain ⟨e,he⟩ := cov (w a) (by rw [← eq,card_pair_eq_two_iff.mpr ab])
    have i := iu e
    rw [he,← eq] at i
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact ne _ he.symm
    · exact ne _ (he.trans same).symm
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair u w hu hw
  refine ⟨σ,fun x y xy => ?_⟩
  let e : E := ⟨s(x,y),xy⟩
  have t : s(u e,w e) = s(x,y) := edge e
  rw [Sym2.eq_iff] at t
  rcases t with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ((congrArg σ ha.symm).trans ((hs e).trans hb))
  · exact Or.inr ((congrArg σ ha.symm).trans ((hs e).trans hb))

private def monoPair (b : V → Bool) (e : Sym2 V) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, b x = b y

omit [Fintype V] [DecidableEq V] in
private lemma monoMk (b : V → Bool) (x y : V) : monoPair b s(x,y) ↔ b x = b y := by
  simp [monoPair,Sym2.mem_iff]; grind

private lemma maxCut (G : SimpleGraph V) [DecidableRel G.Adj] (reg : ∀ x, G.degree x = 4) :
    ∃ b : V → Bool, ∃ σ : Equiv.Perm V, ∀ x y, G.Adj x y → b x = b y → σ x = y ∨ σ y = x := by
  let E (b : V → Bool) := G.edgeFinset.filter (monoPair b)
  obtain ⟨b,_,opt⟩ := exists_min_image univ (fun b => (E b).card) univ_nonempty
  have bounded (x : V) : ((E b).filter (x ∈ ·)).card ≤ 2 := by
    let c (y : V) := if y = x then !(b y) else b y
    have fixed : (E c).filter (x ∉ ·) = (E b).filter (x ∉ ·) := by
      ext e
      simp only [E,mem_filter]
      by_cases hx : x ∈ e
      · simp [hx]
      have same (v) (hv : v ∈ e) : c v = b v := if_neg (show v ≠ x from fun ve => hx (ve ▸ hv))
      have hm : monoPair c e ↔ monoPair b e := by
        unfold monoPair
        exact ⟨fun h v hv w hw => (same v hv).symm.trans ((h v hv w hw).trans (same w hw)),
          fun h v hv w hw => (same v hv).trans ((h v hv w hw).trans (same w hw).symm)⟩
      rw [hm]
    have partition : (E c).filter (x ∈ ·) = G.incidenceFinset x \ (E b).filter (x ∈ ·) := by
      ext e
      rw [incidenceFinset_eq_filter]
      simp only [E,mem_filter,mem_sdiff]
      by_cases hx : x ∈ e
      · obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
        by_cases edge : G.Adj x y
        · have yx := edge.ne.symm
          simp [monoMk,edge,c,yx]; cases b x <;> cases b y <;> decide
        · simp [edge]
      · simp [hx]
    have inside : (E b).filter (x ∈ ·) ⊆ G.incidenceFinset x := by
      rw [incidenceFinset_eq_filter]
      exact filter_subset_filter _ (filter_subset ..)
    have ob := card_filter_add_card_filter_not (s := E b) (x ∈ ·)
    have oc := card_filter_add_card_filter_not (s := E c) (x ∈ ·)
    rw [fixed,partition,card_sdiff_of_subset inside,card_incidenceFinset_eq_degree,reg] at oc
    have best := opt c (mem_univ _)
    omega
  obtain ⟨σ,hs⟩ := edgePerm (E b) (fun e he => G.not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp (mem_filter.mp he).1)) bounded
  exact ⟨b,σ,fun x y xy same => hs x y (mem_filter.mpr ⟨mem_edgeFinset.mpr xy,(monoMk b x y).mpr same⟩)⟩
end

private lemma palettes {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ x, G.degree x = 4) :
    ∃ (f : Equiv.Perm V) (A : V → Finset (Fin 11)), (∀ v, (A v).card = 5) ∧
      ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → Disjoint (A x) (A y) := by
  obtain ⟨b,σ,h⟩ := maxCut G reg
  let P (z : Bool) : Finset (Fin 11) := if z then {0,1,2,3,4} else {5,6,7,8,9}
  refine ⟨σ,fun x => P (b x),fun x => ?_,fun x y xy n m => ?_⟩
  · exact (show ∀ z, (P z).card = 5 by unfold P; decide) _
  · have ne : b x ≠ b y := fun eq => (h x y xy eq).elim n m
    exact (show ∀ a b, a ≠ b → Disjoint (P a) (P b) by unfold P; decide) _ _ ne

theorem OMA.solution : OMA.R_mo_123918_R1_H1_R1.H1 := by
  intro V _ _ G _ _ _ reg _ _ no
  exact False.elim (no (palettes G reg))
