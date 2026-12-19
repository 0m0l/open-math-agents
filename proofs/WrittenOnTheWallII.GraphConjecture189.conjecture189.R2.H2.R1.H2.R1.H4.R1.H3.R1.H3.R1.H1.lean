import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
-- SPDX-License-Identifier: Apache-2.0
-- Auxiliary proofs reused from main of lefttosolve2/open-math-agents:
-- commit eee65ee31e8696f51b0508c0f90c94b16b30cf14.
-- Sources:
-- proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H1.lean
-- proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H4.R1.H3.R1.H2.lean
-- Credits: @ali-hamdan-007, @carl2sheriff, @computerfreak97 and philipsaint.
-- The adjacent-separator counts and closure assembly below are new.
section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end

-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end

-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end

-- Source module Graph189DistanceLayers
section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
end Graph189LowDegreeTwo
end

-- Source module Graph189TraceClosurePublic
section
namespace Graph189
open SimpleGraph Finset
private theorem append_chain {V : Type*} {G : SimpleGraph V} {L R : List V}
    {a b : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (ha : L.getLast? = some a) (hb : R.head? = some b) (h : G.Adj a b) :
    (L ++ R).IsChain G.Adj := by
  apply hl.append hr
  intro x hx y hy
  rw [ha] at hx
  rw [hb] at hy
  have hax : a = x := by simpa using hx
  have hby : b = y := by simpa using hy
  exact hax ▸ hby ▸ h
private theorem reverse_chain {V : Type*} {G : SimpleGraph V} {L : List V}
    (h : L.IsChain G.Adj) :
    L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ h => h.symm)
private theorem split_at_pair {V : Type*} (l : List V) (i : ℕ) (hi : i + 1 < l.length) :
    ∃ P Q, l = P ++ l[i]'(by omega) :: l[i + 1] :: Q := by
  refine ⟨l.take i, l.drop (i + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons (by omega : i < l.length), List.drop_eq_getElem_cons hi]
private theorem trace_of_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} (l : List V)
    (hn : l.Nodup) (hc : l.IsChain G.Adj) (hall : ∀ z : V, z ∈ l) (hne : l ≠ []) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let p := Walk.ofSupport l hne hc
  have hs : p.support = l := Walk.support_ofSupport hne hc
  exact ⟨_, _, p, (Walk.IsPath.mk' (by rwa [hs])).isHamiltonian_of_mem (fun z => by
    rw [hs]
    exact hall z)⟩
private theorem trace_of_permuted_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V} {l W : List V}
    (hn : l.Nodup) (hall : ∀ z : V, z ∈ l) (h : W.Perm l) (hc : W.IsChain G.Adj)
    (x : V) : ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hm (z : V) : z ∈ W := h.mem_iff.mpr (hall z)
  exact trace_of_list W (h.nodup_iff.mpr hn) hc hm (List.ne_nil_of_mem (hm x))
private theorem augmented_chain_excluding {V : Type*} {G : SimpleGraph V} {l : List V}
    {x y : V} (hc : l.IsChain (G ⊔ edge x y).Adj) (h : x ∉ l ∨ y ∉ l) :
    l.IsChain G.Adj := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b P Q he
  have ha : a ∈ l := by rw [he]; simp
  have hb : b ∈ l := by rw [he]; simp
  have hab := List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he
  rcases hab with hab | hab
  · exact hab
  · have hr := (edge_adj x y a b).mp hab
    rcases hr.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (h.elim (fun hn => hn ha) (fun hn => hn hb)).elim
    · exact (h.elim (fun hn => hn hb) (fun hn => hn ha)).elim
private theorem repair_left {V : Type*} {G : SimpleGraph V} {L R : List V}
    {x y u v : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (hxu : G.Adj x u) (hyv : G.Adj y v)
    {P Q : List V} (hcut : L = P ++ u :: v :: Q) :
    ∃ W : List V, W.Perm (L ++ R) ∧ W.IsChain G.Adj := by
  let L₁ := P ++ [u]
  let L₂ := v :: Q
  have hl12 : L = L₁ ++ L₂ := by simpa [L₁,L₂,List.append_assoc] using hcut
  have hl₁ : L₁.IsChain G.Adj := (hl12 ▸ hl).left_of_append
  have hl₂ : L₂.IsChain G.Adj := (hl12 ▸ hl).right_of_append
  have hx₂ : L₂.getLast? = some x := by
    rw [hl12, List.getLast?_append_of_ne_nil _ (by simp [L₂])] at hx
    exact hx
  have hv₂ : L₂.head? = some v := by simp [L₂]
  have hrevH : L₂.reverse.head? = some x := by rwa [List.head?_reverse]
  have hrevL : L₂.reverse.getLast? = some v := by rwa [List.getLast?_reverse]
  have hlast : L₁.getLast? = some u := by simp [L₁]
  refine ⟨L₁ ++ (L₂.reverse ++ R), ?_, ?_⟩
  · apply (((List.reverse_perm L₂).append_right R).append_left L₁).trans
    exact List.Perm.of_eq ((List.append_assoc L₁ L₂ R).symm.trans
      (congrArg (· ++ R) hl12.symm))
  · have hjoin := append_chain (reverse_chain hl₂) hr hrevL hy hyv.symm
    apply append_chain hl₁ hjoin hlast _ hxu.symm
    simp [hrevH]
private theorem repair_right {V : Type*} {G : SimpleGraph V} {L R : List V}
    {x y u v : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (hxu : G.Adj x u) (hyv : G.Adj y v)
    {P Q : List V} (hcut : R = P ++ u :: v :: Q) :
    ∃ W : List V, W.Perm (L ++ R) ∧ W.IsChain G.Adj := by
  have hy' : R.reverse.getLast? = some y := by rwa [List.getLast?_reverse]
  have hx' : L.reverse.head? = some x := by rwa [List.head?_reverse]
  have hcut' : R.reverse = Q.reverse ++ v :: u :: P.reverse := by
    rw [hcut]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  obtain ⟨W, hW, hc⟩ :=
    repair_left (reverse_chain hr) (reverse_chain hl) hy' hx' hyv hxu hcut'
  refine ⟨W, hW.trans ?_, hc⟩
  rw [← List.reverse_append]
  exact List.reverse_perm _
private theorem split_closure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hd : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (P Q : List V) (hn : (P ++ x :: y :: Q).Nodup)
    (hc : (P ++ x :: y :: Q).IsChain (G ⊔ edge x y).Adj)
    (hall : ∀ z : V, z ∈ P ++ x :: y :: Q) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let L := P ++ [x]
  let R := y :: Q
  let l := L ++ R
  have hLRe : l = P ++ x :: y :: Q := by simp [l,L,R,List.append_assoc]
  rw [← hLRe] at hn hc hall
  have hno_x : x ∉ R := by
    intro h
    exact (List.nodup_append.mp hn).2.2 x (by simp [L]) x h rfl
  have hno_y : y ∉ L := by
    intro h
    exact (List.nodup_append.mp hn).2.2 y h y (by simp [R]) rfl
  have hl := augmented_chain_excluding (x := x) (y := y) hc.left_of_append (Or.inr hno_y)
  have hr := augmented_chain_excluding (x := x) (y := y) hc.right_of_append (Or.inl hno_x)
  have hx : L.getLast? = some x := by simp [L]
  have hy : R.head? = some y := by simp [R]
  have hLe : L ≠ [] := by simp [L]
  have hRe : R ≠ [] := by simp [R]
  let s := L.head hLe
  let t := R.getLast hRe
  have hs : L.head? = some s := List.head?_eq_some_head hLe
  have ht : R.getLast? = some t := List.getLast?_eq_some_getLast hRe
  have hst : l.head? = some s := by simp [l,hs]
  have htt : l.getLast? = some t := by simp [l,ht]
  by_cases hxt : G.Adj x t
  · apply trace_of_permuted_chain hn hall ((List.reverse_perm R).append_left L) _ x
    apply append_chain hl (reverse_chain hr) hx _ hxt
    rwa [List.head?_reverse]
  by_cases hys : G.Adj y s
  · apply trace_of_permuted_chain hn hall ((List.reverse_perm L).append_right R) _ x
    apply append_chain (reverse_chain hl) hr _ hy hys.symm
    rwa [List.getLast?_reverse]
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hn]
    have he : l.toFinset = univ := by ext z; simp [hall]
    simp [he]
  let I := Fin (l.length - 1)
  let u (i : I) : V := l[i.val]'(by have := i.isLt; omega)
  let v (i : I) : V := l[i.val+1]'(by have := i.isLt; omega)
  let S : Finset I := univ.filter fun i => G.Adj x (u i)
  let T : Finset I := univ.filter fun i => G.Adj y (v i)
  have hS : G.degree x ≤ S.card := by
    have hsub : G.neighborFinset x ⊆ S.image u := by
      intro z hz
      have hzx := (mem_neighborFinset G x z).mp hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall z)
      have hjlt : j < l.length - 1 := by
        by_contra! hh
        have hj' : j + 1 = l.length := by omega
        have hz : l[j] = t := by
          have hlne : l ≠ [] := List.ne_nil_of_mem (hall x)
          have hget : l.getLast hlne = t := List.getLast_of_getLast?_eq_some htt
          rw [List.getLast_eq_getElem] at hget
          have he : j = l.length - 1 := by omega
          exact he ▸ hget
        exact hxt (hz ▸ hzx)
      refine mem_image.mpr ⟨⟨j,hjlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact hzx
    exact (card_le_card hsub).trans card_image_le
  have hT : G.degree y ≤ T.card := by
    have hsub : G.neighborFinset y ⊆ T.image v := by
      intro z hz
      have hzy := (mem_neighborFinset G y z).mp hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall z)
      have hj0 : 0 < j := by
        by_contra! hh
        have he : j = 0 := by omega
        have hlne : l ≠ [] := List.ne_nil_of_mem (hall x)
        have hget : l.head hlne = s := List.head_of_head?_eq_some hst
        rw [List.head_eq_getElem] at hget
        subst j
        exact hys (hget ▸ hzy)
      have hjlt : j - 1 < l.length - 1 := by omega
      let i : I := ⟨j - 1, hjlt⟩
      have hi : v i = l[j] := by
        change l[j - 1 + 1]'(by omega) = l[j]
        congr 1
        omega
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hzy⟩, hi⟩
    exact (card_le_card hsub).trans card_image_le
  have hpidx : P.length < l.length - 1 := by rw [hLRe]; simp
  let i₀ : I := ⟨P.length, hpidx⟩
  have hu₀ : u i₀ = x := by
    change (L ++ R)[P.length]'(by simp [L, R]) = x
    rw [List.getElem_append_left (by simp [L]), List.getElem_append_right le_rfl]
    simp
  have hv₀ : v i₀ = y := by
    change (L ++ R)[P.length + 1]'(by simp [L, R]) = y
    rw [List.getElem_append_right (by simp [L])]
    simp [L, R]
  have hout : i₀ ∉ S ∪ T := by
    simp [S,T,hu₀,hv₀]
  have hcap : (S ∪ T).card < l.length - 1 := by
    have hne : S ∪ T ≠ (univ : Finset I) := fun h => hout (h ▸ mem_univ _)
    have hh := card_lt_card (ssubset_univ_iff.mpr hne)
    simpa [I] using hh
  obtain ⟨i, hiS, hiT⟩ : ∃ i, i ∈ S ∧ i ∈ T := by
    by_contra! h
    have hdis : Disjoint S T := disjoint_left.mpr h
    have hcard := card_union_of_disjoint hdis
    omega
  have hxu : G.Adj x (u i) := (mem_filter.mp hiS).2
  have hyv : G.Adj y (v i) := (mem_filter.mp hiT).2
  have hin : i.val ≠ P.length := by
    intro h
    have hi0 : i = i₀ := Fin.ext h
    exact hout (mem_union_left _ (hi0 ▸ hiS))
  have hit := i.isLt
  have hLv : L.length = P.length + 1 := by simp [L]
  rcases lt_or_gt_of_ne hin with hbefore | hafter
  · have hixy : i.val + 1 < L.length := by omega
    obtain ⟨A,B,hAB⟩ := split_at_pair L i.val hixy
    have hu : u i = L[i.val]'(by omega) := List.getElem_append_left (by omega)
    have hv : v i = L[i.val+1] := List.getElem_append_left hixy
    rw [← hu, ← hv] at hAB
    obtain ⟨W, hw, hWc⟩ := repair_left hl hr hx hy hxu hyv hAB
    exact trace_of_permuted_chain hn hall hw hWc x
  · let j := i.val - L.length
    have hlen' : l.length = L.length + R.length := List.length_append
    have hj : j + 1 < R.length := by dsimp [j]; omega
    obtain ⟨A,B,hAB⟩ := split_at_pair R j hj
    have hu : u i = R[j]'(by omega) := List.getElem_append_right (by omega)
    have hv : v i = R[j+1] := by
      unfold v
      change (L ++ R)[i.val+1] = R[j+1]
      rw [List.getElem_append_right (by omega)]
      congr 1
      dsimp [j]
      omega
    rw [← hu, ← hv] at hAB
    obtain ⟨W, hw, hWc⟩ := repair_right hl hr hx hy hxu hyv hAB
    exact trace_of_permuted_chain hn hall hw hWc x
theorem traceable_of_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (_hne : x ≠ y) (_hxy : ¬ G.Adj x y)
    (hd : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (hpath : ∃ a b : V, ∃ p : (G ⊔ edge x y).Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a,b,p,hp⟩ := hpath
  let l := p.support
  have hn := hp.isPath.support_nodup
  have hall := hp.mem_support
  have hc := p.isChain_adj_support
  by_cases hG : l.IsChain G.Adj
  · exact trace_of_list l hn hG hall p.support_ne_nil
  obtain ⟨i, hi, hbad⟩ := List.exists_not_getElem_of_not_isChain hG
  obtain ⟨P,Q,he⟩ := split_at_pair l i hi
  have hu : (G ⊔ edge x y).Adj l[i] l[i+1] :=
    List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he
  rcases hu with h | h
  · exact (hbad h).elim
  have hh := (edge_adj x y _ _).mp h
  rcases hh.1 with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy] at he
    exact split_closure hd P Q (he ▸ hn) (he ▸ hc) (he ▸ hall)
  · rw [hx,hy] at he
    have hc' : l.IsChain (G ⊔ edge y x).Adj := by simpa only [edge_comm y x] using hc
    exact split_closure (by omega) P Q (he ▸ hn) (he ▸ hc') (he ▸ hall)
end Graph189
end

-- Source module Graph189FanCycle
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} {G : SimpleGraph V}
private def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b
private lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
private lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)
private lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    ∃ x, ∃ Q : G.Walk x x, Q.IsCycle ∧ Q.length = c.length := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_some_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega
private lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl
private lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
private theorem rotate_low {low : V} {first : V} {T : List V}
    (nd : (low :: first :: T).Nodup) (ch : (low :: first :: T).IsChain G.Adj)
    (maximal : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ (low :: first :: T).length)
    {w : V} (ew : G.Adj low w) (diff : w ≠ first) :
    ∃ L : List V, L.Perm (low :: first :: T) ∧ L.IsChain G.Adj ∧
      L.head? ≠ some low ∧ L.getLast? ≠ some low := by
  classical
  have mem : w ∈ T := by
    by_contra h
    have outside : w ∉ low :: first :: T := by simp [ew.ne.symm,diff,h]
    have ext := maximal (w :: low :: first :: T) (nd.cons outside)
      (List.IsChain.cons_of_ne_nil (by simp) ch ew.symm)
    simp at ext
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  let S := low :: first :: A
  let R := w :: B
  change (S ++ R).Nodup at nd
  change (S ++ R).IsChain _ at ch
  have rev : S.reverse.IsChain G.Adj := List.isChain_reverse.mpr
    (ch.left_of_append.imp fun _ _ e => e.symm)
  have chain : (S.reverse ++ R).IsChain G.Adj := by
    apply rev.append ch.right_of_append
    intro a ha b hb
    have av : low = a := by simpa [S] using ha
    have bv : w = b := by simpa [R] using hb
    exact av ▸ bv ▸ ew
  have outside : low ∉ (first :: A) ++ R := (List.nodup_cons.mp nd).1
  have head : (S.reverse ++ R).head? ≠ some low := by
    intro h
    rw [List.head?_append_of_ne_nil _ (by simp [S]),List.head?_reverse] at h
    have last : (first :: A).getLast? = some low := by simpa [S] using h
    exact outside (List.mem_append_left _ (List.mem_of_getLast? last))
  have last : (S.reverse ++ R).getLast? ≠ some low := by
    intro h
    have lastR : R.getLast? = some low := by simpa [R,List.getLast?_append] using h
    exact outside (List.mem_append_right _ (List.mem_of_getLast? lastR))
  exact ⟨_,(List.reverse_perm S).append_right R,chain,head,last⟩
variable [Fintype V] [DecidableEq V]
theorem longest_high_ends [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ 3 ≤ l.length ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low ∧
      ∀ t : List V, t.Nodup → t.IsChain G.Adj → t.length ≤ l.length := by
  classical
  have count : 1 < (G.neighborFinset low).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp count
  have ea := (G.mem_neighborFinset _ _).mp hu
  have eb := (G.mem_neighborFinset _ _).mp hv
  let Good := fun n => ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  have nd3 : [u,low,v].Nodup := by simp [ea.ne.symm,eb.ne,uv]
  have base : Good 3 := ⟨[u,low,v],nd3,by simpa using And.intro ea.symm eb,rfl⟩
  obtain ⟨L,nd,ch,sz⟩ := Nat.findGreatest_spec (by simpa using nd3.length_le_card) base
  have maximal (t : List V) (tn : t.Nodup) (tc : t.IsChain G.Adj) : t.length ≤ L.length := by
    rw [sz]; exact Nat.le_findGreatest tn.length_le_card (show Good t.length from ⟨t,tn,tc,rfl⟩)
  have three := maximal _ nd3 (show [u,low,v].IsChain G.Adj by simpa using And.intro ea.symm eb)
  change 3 ≤ L.length at three
  have orient (A : List V) (perm : A.Perm L) (ac : A.IsChain G.Adj) (head : A.head? = some low) :
      ∃ t : List V, t.Perm L ∧ t.IsChain G.Adj ∧ t.head? ≠ some low ∧ t.getLast? ≠ some low := by
    cases A with
    | nil => simp at head
    | cons a A =>
      have ae : a = low := by simpa using head
      subst a
      cases A with
      | nil => have e := perm.length_eq; simp at e; omega
      | cons b T =>
        have bound (t : List V) (ht : t.Nodup) (hc : t.IsChain G.Adj) := (maximal t ht hc).trans_eq perm.length_eq.symm
        have rotate (w : V) (hw : G.Adj low w) (dw : w ≠ b) :=
          rotate_low (perm.nodup_iff.mpr nd) ac bound hw dw
        obtain ⟨t,tt,tc,t0,t1⟩ := (show ∃ t : List V, t.Perm (low :: b :: T) ∧ t.IsChain G.Adj ∧
            t.head? ≠ some low ∧ t.getLast? ≠ some low from by
          by_cases e : u = b
          · exact rotate v eb (fun h => uv (e.trans h.symm))
          exact rotate u ea e)
        exact ⟨t,tt.trans perm,tc,t0,t1⟩
  obtain ⟨l,perm,chain,h0,h1⟩ : ∃ l : List V, l.Perm L ∧ l.IsChain G.Adj ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low := by
    by_cases h0 : L.head? = some low
    · exact orient L (.refl _) ch h0
    by_cases h1 : L.getLast? = some low
    · exact orient L.reverse (List.reverse_perm _) (List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)) (by simpa using h1)
    exact ⟨L,.refl _,ch,h0,h1⟩
  exact ⟨l,perm.nodup_iff.mpr nd,chain,three.trans_eq perm.length_eq.symm,h0,h1,
    fun t tn tc => (maximal t tn tc).trans_eq perm.length_eq.symm⟩
def leftMarks [DecidableRel G.Adj] (l : List V) (x : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj x (l.getD (j+1) x))
def rightMarks [DecidableRel G.Adj] (l : List V) (x y : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj (l.getD j x) y)
theorem endpoint_marks [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length) :
    G.degree (l.head hl_ne) ≤ (leftMarks (G:=G) l (l.head hl_ne)).card ∧
    G.degree (l.getLast hl_ne) ≤ (rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)).card := by
  classical
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  exact ⟨hS,hT⟩
theorem spanning_of_common_mark [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj) (h3 : 3 ≤ l.length)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length)
    (conn : G.Preconnected) {j : ℕ} (hjS : j ∈ leftMarks (G:=G) l (l.head hl_ne))
    (hjT : j ∈ rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  let n := Fintype.card V
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj q0 (l.getD (j+1) q0)) at hjS
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj (l.getD j q0) z) at hjT
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  have hall : ∀ w, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := conn q0 w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
    have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (d.snd :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (d.snd :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro y hy
      rw [hc'h] at hy
      simp at hy
      subst hy
      exact (d.adj).symm
    have := hmax _ hnd' hch'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hmn' : m = n := by
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, Finset.card_univ] at h2
    dsimp [m,n]
    omega
  obtain ⟨a,Q,hQ,size⟩ := cycle_of_list c hcnd hcyc (by rw [hperm.length_eq]; exact h3)
  exact ⟨a,Q,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hQ,size.trans (hperm.length_eq.trans hmn')⟩⟩
theorem small_cycle [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low)
    (conn : G.Preconnected) (high : ∀ v, v ≠ low → Fintype.card V ≤ 2 * G.degree v) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  obtain ⟨l,hlnd,hlch,h3,head,last,hmax⟩ := longest_high_ends low atLeastTwo
  let n := Fintype.card V
  have hl_ne : l ≠ [] := by rintro rfl; simp at h3
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  let S := leftMarks (G:=G) l q0
  let T := rightMarks (G:=G) l q0 z
  obtain ⟨hS,hT⟩ := endpoint_marks hl_ne hlnd hlch hmax
  change G.degree q0 ≤ S.card at hS
  change G.degree z ≤ T.card at hT
  have hmn : m ≤ Fintype.card V := hlnd.length_le_card
  have hdq := high q0 (fun eq => head ((List.head?_eq_some_head hl_ne).trans (congrArg some eq)))
  have hdz := high z (fun eq => last ((List.getLast?_eq_some_getLast hl_ne).trans (congrArg some eq)))
  obtain ⟨j, hjS, hjT⟩ : ∃ j, j ∈ S ∧ j ∈ T := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr hcon
    have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    change m ≤ Fintype.card V at hmn
    omega
  exact spanning_of_common_mark hl_ne hlnd hlch h3 hmax conn hjS hjT
end Graph189FanCycle
end

-- Source module Graph189SmallRoot
section
section
namespace Graph189SmallRoot
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem trace_of_clique_extension {G : SimpleGraph V} [DecidableRel G.Adj]
    (high : V → Prop) (k : ℕ) (horder : Fintype.card V ≤ 2 * k + 1)
    (hdegree : ∀ x, high x → k ≤ G.degree x)
    (finish : ∀ K : SimpleGraph V, G ≤ K →
      (∀ x y, high x → high y → x ≠ y → K.Adj x y) →
      ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let T (K : SimpleGraph V) := ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian
  change T G
  by_contra hn
  obtain ⟨K, hGK, hm⟩ := Finite.exists_le_maximal (p := fun K => ¬ T K) hn
  apply hm.prop
  apply finish K hGK
  intro x y hx hy hne
  have mono (v : V) : G.degree v ≤ K.degree v := by
    apply Finset.card_le_card
    intro u hu
    exact (K.mem_neighborFinset _ _).mpr (hGK ((G.mem_neighborFinset _ _).mp hu))
  have hsum : Fintype.card V ≤ K.degree x + K.degree y + 1 := by
    have := (hdegree x hx).trans (mono x)
    have := (hdegree y hy).trans (mono y)
    omega
  by_contra hxy
  have hnot : ¬ T (K ⊔ edge x y) := fun hp =>
    hm.prop (Graph189.traceable_of_sup_edge hne hxy hsum hp)
  exact hxy (hm.le_of_ge hnot le_sup_left
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)))
end Graph189SmallRoot
end
end

-- Source module Graph189ExteriorPopulation
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem degree_induce_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = ((G.neighborFinset x.val).filter (fun v => v ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have same : ((G.induce S).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((G.induce S).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨he,hs⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hs⟩,((G.induce S).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp he),rfl⟩
  have card := congrArg Finset.card same
  rwa [card_map,(G.induce S).card_neighborFinset_eq_degree] at card
end Graph189ExteriorDegreeCycle
end

-- Source module Graph189DenseSideRoute
section
open SimpleGraph Finset
namespace Graph189DenseSideRoute
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def Route (G : SimpleGraph V) (W : Finset V) (u : V) (loss : ℕ) : Prop :=
  ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ G.Adj u a ∧ (∀ v∈p.support, v∈W) ∧
    W.card ≤ p.support.length+loss
theorem retained (W T : Finset V) (closed : ∀ x∈W, ∀ y, G.Adj x y → y∉W → y∈T)
    (x : W) : G.degree x.val≤(G.induce (W:Set V)).degree x+T.card := by
  classical
  let N := (G.neighborFinset x.val).filter (fun y => y∈(W:Set V))
  have inc : G.neighborFinset x.val⊆N∪T := by
    intro y hy
    by_cases h : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    · exact mem_union_right _ (closed x.val x.property y ((G.mem_neighborFinset _ _).mp hy) h)
  have cnt := (card_le_card inc).trans (card_union_le N T)
  rw [G.card_neighborFinset_eq_degree] at cnt
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact cnt
end Graph189DenseSideRoute
end

-- Source module Graph189PortLabels
section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
end Graph189PortLabels
end

-- Source module Graph189PortDifference
section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [DecidableRel G.Adj] in
theorem even_cover (R Y : Finset V) (k : ℕ) (dis : Disjoint R Y)
    (cap : ∀ a, G.distEven a ≤ k+1)
    (cover : ∀ v ∈ Y, ∃ a ∈ R, Even (G.dist a v)) : Y.card ≤ R.card*k := by
  classical
  let E (a : V) := (univ.filter (fun y => Even (G.dist a y))).erase a
  have count (a : V) : (E a).card ≤ k := by
    have self : a ∈ univ.filter (fun y => Even (G.dist a y)) := by simp
    have c := card_erase_of_mem self
    have ca := cap a
    change (univ.filter (fun y => Even (G.dist a y))).card ≤ k+1 at ca
    dsimp [E]; omega
  have incl : Y ⊆ R.biUnion E := by
    intro y hy
    obtain ⟨a,ha,he⟩ := cover y hy
    exact mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨fun eq => (Finset.disjoint_left.mp dis ha) (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  calc Y.card ≤ (R.biUnion E).card := card_le_card incl
       _ ≤ ∑ a ∈ R, (E a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ R, k := Finset.sum_le_sum (fun a _ => count a)
       _ = _ := by simp
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
end Graph189PortDifference
end

-- Source module Graph189TwofoldCover
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
theorem outside_quota {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1)
    (Y : Finset V) {u : V} (outside : u ∉ Y) :
    (Y.filter (fun y => Even (G.dist u y))).card ≤ k := by
  classical
  let E := univ.filter (fun y => Even (G.dist u y))
  have su : u ∈ E := by simp [E]
  have incl : Y.filter (fun y => Even (G.dist u y)) ⊆ E.erase u := by
    intro y hy
    obtain ⟨ym,ye⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq => outside (eq ▸ ym),mem_filter.mpr ⟨mem_univ _,ye⟩⟩
  have h := card_le_card incl
  have he := card_erase_add_one su
  have hcap : E.card ≤ k+1 := cap u
  omega
variable [Nontrivial V] [DecidableRel G.Adj]
end Graph189TwofoldCover
end

-- Source module Graph189BalancedSideRoutes
section
open SimpleGraph Finset Graph189DenseSideRoute
namespace Graph189BalancedSideRoutes
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {p q : V}
theorem retained_at (W T : Finset V) (a : W)
    (exit : ∀y,G.Adj a.val y → y∉W → y∈T) :
    G.degree a.val≤(G.induce (W:Set V)).degree a+T.card := by
  classical
  let N := (G.neighborFinset a.val).filter (fun y => y∈(W:Set V))
  have sub : G.neighborFinset a.val⊆N∪T := by
    intro y h
    by_cases wy : y∈W
    · exact mem_union_left _ (mem_filter.mpr ⟨h,wy⟩)
    · exact mem_union_right _ (exit y ((G.mem_neighborFinset _ _).mp h) wy)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at count
  rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
  exact count
end Graph189BalancedSideRoutes
end

-- Source module Graph189BoundaryDebit
section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end

-- Source module Graph189TwoCutSingleton
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoCutSingleton
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem joined {a b c d : V} (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath) (edge : G.Adj b c)
    (apart : List.Disjoint p.support q.support) :
    ∃ r : G.Walk a d, r.IsPath ∧ r.support=p.support++q.support := by
  let r := p.append (.cons edge q)
  have eq : r.support=p.support++q.support := by simp [r,Walk.support_append]
  exact ⟨r,Walk.IsPath.mk' (eq ▸ hp.support_nodup.append hq.support_nodup apart),eq⟩
end Graph189TwoCutSingleton
end

section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*}
/-- Adjoin a marker of degree one next to c. -/
def marked (G : SimpleGraph V) (c : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y = c
    | some x, none => x = c
    | some x, some y => G.Adj x y
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    intro x
    cases x
    · exact id
    · exact G.loopless.irrefl _

end Graph189SmallRoot
end

section
namespace Graph189

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
private theorem chain_of_clique_list {s : V → Prop} {L : List V}
    (hn : L.Nodup) (hm : ∀ x ∈ L, s x)
    (hclique : ∀ {u v}, s u → s v → u ≠ v → G.Adj u v) :
    L.IsChain G.Adj :=
  List.Pairwise.isChain (hn.imp_of_mem (fun {_ _} ha hb hne =>
    hclique (hm _ ha) (hm _ hb) hne))

/-- A finite clique has a spanning path starting at any prescribed member. -/
theorem rootedCliqueList (s : Finset V) {r : V} (hr : r ∈ s)
    (hclique : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → G.Adj u v) :
    ∃ L : List V, L.head? = some r ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x ∈ s := by
  let L := r :: (s.erase r).toList
  have hm (x : V) : x ∈ L ↔ x ∈ s := by
    by_cases hx : x = r <;> simp [L, hx, hr]
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
  exact ⟨L, rfl, hn, chain_of_clique_list hn (fun x hx => (hm x).mp hx) hclique, hm⟩

/-- A finite clique has a spanning path between distinct prescribed members. -/
theorem rootedCliqueBetweenList (s : Finset V) {r t : V}
    (hr : r ∈ s) (ht : t ∈ s) (hrt : r ≠ t)
    (hclique : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → G.Adj u v) :
    ∃ L : List V, L.head? = some r ∧ L.getLast? = some t ∧
      L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x, x ∈ L ↔ x ∈ s := by
  let L := r :: (((s.erase r).erase t).toList ++ [t])
  have hm (x : V) : x ∈ L ↔ x ∈ s := by
    by_cases hxr : x = r
    · simp [L, hxr, hr]
    by_cases hxt : x = t
    · simp [L, hxt, ht]
    · simp [L, hxr, hxt]
  have hn : L.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [hrt], List.nodup_append.mpr ⟨Finset.nodup_toList _, by simp, ?_⟩⟩
    intro x hx y hy hxy
    have hyt : y = t := by simpa using hy
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hx)).1 (hxy.trans hyt)
  have hlast : L.getLast? = some t := by simp [L, List.getLast?_cons, List.getLast?_append]
  exact ⟨L, rfl, hlast, hn, chain_of_clique_list hn (fun x hx => (hm x).mp hx) hclique, hm⟩

/-- A graph that is a clique except at z has a rooted spanning path if z has a
clique neighbor different from the root, or if the root is z itself. -/
theorem rootedCliqueExceptList (s : Finset V) {r z : V}
    (hr : r ∈ s) (hz : z ∈ s)
    (hclique : ∀ {u v}, u ∈ s.erase z → v ∈ s.erase z → u ≠ v → G.Adj u v)
    (hcontact : ∃ u ∈ s.erase z, G.Adj z u ∧ (r = z ∨ r ≠ u)) :
    ∃ L : List V, L.head? = some r ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x ∈ s := by
  obtain ⟨u, hu, hzu, hroot⟩ := hcontact
  by_cases hrz : r = z
  · subst r
    obtain ⟨L, hhead, hn, hc, hm⟩ := rootedCliqueList (G := G) (s.erase z) hu hclique
    refine ⟨z :: L, rfl, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hmz => (Finset.mem_erase.mp ((hm z).mp hmz)).1 rfl, hn⟩
    · exact hc.cons (by simpa [hhead] using hzu)
    · intro x
      by_cases hx : x = z <;> simp [hx, hz, hm]
  · have hru : r ≠ u := hroot.resolve_left hrz
    obtain ⟨L, hhead, hlast, hn, hc, hm⟩ :=
      rootedCliqueBetweenList (G := G) (s.erase z) (Finset.mem_erase.mpr ⟨hrz,hr⟩) hu hru hclique
    refine ⟨L ++ [z], ?_, ?_, ?_, ?_⟩
    · have hne : L ≠ [] := by intro he; simp [he] at hhead
      rwa [List.head?_append_of_ne_nil _ hne]
    · apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro x hx y hy hxy
      have hyz : y = z := by simpa using hy
      exact (Finset.mem_erase.mp ((hm x).mp hx)).1 (hxy.trans hyz)
    · apply hc.append (List.IsChain.singleton z)
      intro x hx y hy
      have hux : u = x := by simpa [hlast] using hx
      have hzy : z = y := by simpa using hy
      exact hux ▸ hzy ▸ hzu.symm
    · intro x
      by_cases hx : x = z <;> simp [hx, hz, hm]

/-- Span a core from its gate after closure has made all but at most one core
vertex a clique. Two internal neighbors suffice for the exceptional vertex. -/
theorem rootedGateCliqueList (A : Finset V) {c : V} (hc : c ∉ A)
    (hcontact : ∃ u ∈ A, G.Adj c u)
    (hshape : (∀ {u v}, u ∈ A → v ∈ A → u ≠ v → G.Adj u v) ∨
      ∃ z ∈ A, ∀ {u v}, u ∈ A.erase z → v ∈ A.erase z → u ≠ v → G.Adj u v)
    (htwo : ∀ u ∈ A, ∃ x ∈ insert c A, ∃ y ∈ insert c A,
      x ≠ y ∧ G.Adj u x ∧ G.Adj u y) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  suffices h : ∃ u, G.Adj c u ∧ ∃ L : List V, L.head? = some u ∧
      L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x, x ∈ L ↔ x ∈ A by
    obtain ⟨u, hcu, L, hhead, hn, hchain, hm⟩ := h
    refine ⟨c :: L, rfl, List.nodup_cons.mpr ⟨fun h => hc ((hm c).mp h), hn⟩, ?_, ?_⟩
    · exact hchain.cons (by simpa [hhead] using hcu)
    · intro x
      simp [hm, eq_comm]
  obtain ⟨u, hu, hcu⟩ := hcontact
  rcases hshape with hclique | ⟨z, hz, hclique⟩
  · exact ⟨u, hcu, rootedCliqueList (G := G) A hu hclique⟩
  obtain ⟨x, hx, y, hy, hxy, hzx, hzy⟩ := htwo z hz
  by_cases hcz : G.Adj c z
  · refine ⟨z, hcz, rootedCliqueExceptList (G := G) A hz hz hclique ?_⟩
    by_cases hxc : x = c
    · have hyc : y ≠ c := fun he => hxy (hxc.trans he.symm)
      exact ⟨y, Finset.mem_erase.mpr ⟨hzy.ne.symm, (Finset.mem_insert.mp hy).resolve_left hyc⟩,
        hzy, Or.inl rfl⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hzx.ne.symm, (Finset.mem_insert.mp hx).resolve_left hxc⟩,
        hzx, Or.inl rfl⟩
  · refine ⟨u, hcu, rootedCliqueExceptList (G := G) A hu hz hclique ?_⟩
    have hxc : x ≠ c := fun he => hcz (he ▸ hzx).symm
    have hyc : y ≠ c := fun he => hcz (he ▸ hzy).symm
    by_cases hxu : x = u
    · have huy : u ≠ y := fun he => hxy (hxu.trans he)
      exact ⟨y, Finset.mem_erase.mpr ⟨hzy.ne.symm, (Finset.mem_insert.mp hy).resolve_left hyc⟩,
        hzy, Or.inr huy⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hzx.ne.symm, (Finset.mem_insert.mp hx).resolve_left hxc⟩,
        hzx, Or.inr (fun he => hxu he.symm)⟩

end Graph189
end

section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {c : V}

private theorem contact_eq {a : Option V} (h : (marked G c).Adj a none) :
    a = some c := by
  cases a with
  | none => exact False.elim h
  | some a => exact congrArg some h

private theorem endpoint : ∀ (l : List (Option V)), l.Nodup →
    l.IsChain (marked G c).Adj → none ∈ l →
    l.head? = some none ∨ l.getLast? = some none
  | [], _, _, hm => by simp at hm
  | [a], _, _, hm => by
    have h : none = a := by simpa using hm
    exact Or.inl (by simp [← h])
  | a :: b :: l, hn, hc, hm => by
    by_cases ha : a = none
    · exact Or.inl (by simp [ha])
    have mem : none ∈ b :: l := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
    rcases endpoint (b :: l) (List.nodup_cons.mp hn).2
        (List.isChain_cons_cons.mp hc).2 mem with first | last
    · have hb : b = none := by simpa using first
      subst b
      cases l with
      | nil => exact Or.inr (by simp)
      | cons d t =>
        have links := List.isChain_cons_cons.mp hc
        have ad : a = d := (contact_eq links.1).trans
          (contact_eq (List.isChain_cons_cons.mp links.2).1.symm).symm
        exact False.elim ((List.nodup_cons.mp hn).1 (by simp [ad]))
    · exact Or.inr (by simpa using last)

private theorem all_some : ∀ (l : List (Option V)), none ∉ l →
    ∃ s : List V, l = s.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, hn => False.elim (hn (by simp))
  | some x :: xs, hn => by
    obtain ⟨ys, hy⟩ := all_some xs (fun h => hn (List.mem_cons_of_mem _ h))
    exact ⟨x :: ys, by simp [hy]⟩

theorem rooted_of_marked_traceable [DecidableEq V]
    (h : ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v, v ∈ L := by
  obtain ⟨_, _, p, hp⟩ := h
  have orient : ∃ l : List (Option V), l.head? = some none ∧ l.Nodup ∧
      l.IsChain (marked G c).Adj ∧ ∀ w, w ∈ l := by
    rcases endpoint p.support hp.isPath.support_nodup p.isChain_adj_support
      (hp.mem_support none) with left | right
    · exact ⟨_, left, hp.isPath.support_nodup, p.isChain_adj_support, hp.mem_support⟩
    · refine ⟨p.support.reverse, by simpa using right, by simpa using hp.isPath.support_nodup,
        List.isChain_reverse.mpr (p.isChain_adj_support.imp fun _ _ e => e.symm), ?_⟩
      simpa using hp.mem_support
  obtain ⟨l, first, nodup, chain, full⟩ := orient
  cases l with
  | nil => simp at first
  | cons m r =>
    have hm : m = none := by simpa using first
    subst m
    obtain ⟨s, rfl⟩ := all_some r (List.nodup_cons.mp nodup).1
    have all (v : V) : v ∈ s := by simpa using full (some v)
    have sc : s.IsChain G.Adj :=
      (List.isChain_map some).mp chain.tail
    refine ⟨s, ?_, List.Nodup.of_map some (List.nodup_cons.mp nodup).2, sc, all⟩
    cases s with
    | nil => exact False.elim (by simpa using all c)
    | cons x xs =>
      have hxc : x = c := (List.isChain_cons_cons.mp chain).1
      simp [hxc]
end Graph189SmallRoot
end


open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1

namespace Graph189AdjacentCut

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V}

lemma cross_metric (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    {x y : V} (xa : x∈A) (yb : y∈B) :
    G.dist x y = min (G.dist x p+G.dist p y) (G.dist x q+G.dist q y) := by
  apply le_antisymm
  · exact le_min (hc.dist_triangle) (hc.dist_triangle)
  · obtain ⟨r,len⟩ := (hc x y).exists_walk_length_eq_dist
    obtain ⟨i,si,hit⟩ := sides.meets xa yb r
    have split := congrArg Walk.length (Walk.take_spec r hit)
    rw [Walk.length_append] at split
    have left := G.dist_le (r.takeUntil i hit)
    have right := G.dist_le (r.dropUntil i hit)
    rcases (show i=p ∨ i=q by simpa using si) with rfl|rfl <;> omega

lemma private_metric (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B {p,q})
    (edge : G.Adj p q) {b : V} (bb : b∈B) (bp : G.Adj b p) (bq : ¬G.Adj b q)
    {x : V} (xa : x∈A) : G.dist b x=G.dist p x+1 := by
  have apart : q≠b := fun eq => Finset.disjoint_left.mp sides.right_cut bb (by simp [eq])
  have two := Graph189LowDegreeTwo.two_edges edge.symm bp.symm apart (fun e => bq e.symm)
  have h := cross_metric hc sides xa bb
  have step := edge.diff_dist_adj (u:=x)
  rw [dist_eq_one_iff_adj.mpr bp.symm,two] at h
  rw [G.dist_comm (u:=b) (v:=x),h,G.dist_comm (u:=p) (v:=x)]
  omega

lemma two_cover (T : Finset V) (u v : V)
    (cover : ∀x∈T,Even (G.dist u x) ∨ Even (G.dist v x)) :
    T.card ≤ (T.filter (fun x => Even (G.dist u x))).card +
      (T.filter (fun x => Even (G.dist v x))).card := by
  classical
  have sub : T ⊆ (T.filter (fun x => Even (G.dist u x)))∪
      (T.filter (fun x => Even (G.dist v x))) := by
    intro x hx
    rcases cover x hx with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

lemma quota_bonus {k : ℕ} (cap : ∀v,G.distEven v≤k+1)
    (T : Finset V) (u v : V) (uout : u∉T) (vout : v∉T) (ne : u≠v)
    (even : Even (G.dist u v)) : (T.filter (fun x => Even (G.dist u x))).card+1≤k := by
  classical
  have no : u∉insert v T := by simp [uout,ne]
  have h := Graph189TwofoldCover.outside_quota cap (insert v T) no
  have e : (insert v T).filter (fun x => Even (G.dist u x))=
      insert v (T.filter (fun x => Even (G.dist u x))) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h, he⟩
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨h, he⟩
    · rintro (rfl | ⟨h, he⟩)
      · exact ⟨Or.inl rfl, even⟩
      · exact ⟨Or.inr h, he⟩
  rw [e,card_insert_of_notMem (fun h => vout (mem_filter.mp h).1)] at h
  omega

lemma left_small (hc : G.Connected) (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (edge : G.Adj p q)
    {b c : V} (bb : b∈B) (cb : c∈B)
    (bp : G.Adj b p) (bq : ¬G.Adj b q) (cq : G.Adj c q) (cp : ¬G.Adj c p) :
    A.card+2≤2*G.secondSmallestDegree := by
  classical
  have pA : p∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have qA : q∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have bA : b∉A := fun h => Finset.disjoint_left.mp sides.apart h bb
  have cA : c∉A := fun h => Finset.disjoint_left.mp sides.apart h cb
  have pc : p≠c := fun e => Finset.disjoint_left.mp sides.right_cut cb (by simp [e])
  have qb : q≠b := fun e => Finset.disjoint_left.mp sides.right_cut bb (by simp [e])
  have pc2 := Graph189LowDegreeTwo.two_edges edge cq.symm pc (fun e => cp e.symm)
  have bq2 := Graph189LowDegreeTwo.two_edges bp edge qb.symm bq
  have hp := quota_bonus cap A p c pA cA pc (by rw [pc2]; decide)
  have hb := quota_bonus cap A b q bA qA qb.symm (by rw [bq2]; decide)
  have h := two_cover A p b (fun x hx => by
    have metric := private_metric hc sides edge bb bp bq hx
    rw [metric]
    simp only [Nat.even_iff]
    omega)
  omega

lemma private_impossible (hc : G.Connected) (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (large : 3*G.secondSmallestDegree+3≤Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (edge : G.Adj p q)
    {a b : V} (aa : a∈A) (bb : b∈B)
    (ap : G.Adj a p) (aq : ¬G.Adj a q) (bp : G.Adj b p) (bq : ¬G.Adj b q) : False := by
  classical
  let ep := univ.filter (fun x => Even (G.dist p x))
  let ea := univ.filter (fun x => Even (G.dist a x))
  let eb := univ.filter (fun x => Even (G.dist b x))
  have abne : a≠b := fun e => Finset.disjoint_left.mp sides.apart aa (e ▸ bb)
  have ab2 := Graph189PortDifference.cross_two hc sides aa bb ap bp.symm
  have qab : q≠a := fun e => Finset.disjoint_left.mp sides.left_cut aa (by simp [e])
  have qbb : q≠b := fun e => Finset.disjoint_left.mp sides.right_cut bb (by simp [e])
  have qa2 := Graph189LowDegreeTwo.two_edges edge.symm ap.symm qab (fun e => aq e.symm)
  have qb2 := Graph189LowDegreeTwo.two_edges edge.symm bp.symm qbb (fun e => bq e.symm)
  have aea : a∈ea := by simp [ea]
  have bea : b∈ea := by simp [ea,ab2]
  have beb : b∈eb := by simp [eb]
  have aeb : a∈eb := by simp [eb,G.dist_comm (u:=b) (v:=a),ab2]
  have cover : (univ : Finset V)⊆ep∪(ea∪eb) := by
    intro x _
    rcases sides.cover x with xa|xb|xs
    · have d := private_metric hc sides edge bb bp bq xa
      have h : Even (G.dist p x) ∨ Even (G.dist b x) := by rw [d]; simp only [Nat.even_iff]; omega
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · have d := private_metric hc sides.swap edge aa ap aq xb
      have h : Even (G.dist p x) ∨ Even (G.dist a x) := by rw [d]; simp only [Nat.even_iff]; omega
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    · rcases (show x=p ∨ x=q by simpa using xs) with xp|xq
      · subst x; simp [ep]
      · subst x
        exact mem_union_right _ (mem_union_left _ (by simp [ea,G.dist_comm (u:=a) (v:=q),qa2]))
  have meet : ({a,b}:Finset V)⊆ea∩eb := by
    intro x hx
    rcases (show x=a ∨ x=b by simpa using hx) with rfl|rfl
    · exact mem_inter.mpr ⟨aea,aeb⟩
    · exact mem_inter.mpr ⟨bea,beb⟩
  have cnt := card_le_card cover
  have m := card_le_card meet
  have u := card_union_le ep (ea∪eb)
  have eq := card_union_add_card_inter ea eb
  have hp : ep.card≤G.secondSmallestDegree+1 := cap p
  have ha : ea.card≤G.secondSmallestDegree+1 := cap a
  have hb : eb.card≤G.secondSmallestDegree+1 := cap b
  rw [card_univ] at cnt
  rw [card_pair abne] at m
  omega

lemma total (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q) :
    A.card+B.card+2=Fintype.card V := by
  have all : A∪B∪{p,q}=univ := eq_univ_of_forall (by
    intro u
    rcases sides.cover u with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h)
  have count := congrArg Finset.card all
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨sides.left_cut,sides.right_cut⟩),
    card_union_of_disjoint sides.apart,card_pair ne,card_univ] at count

lemma side_degree (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    {x : V} (xa : x∈A) : G.degree x ≤ A.card+1 := by
  classical
  have h := Graph189DenseSideRoute.retained (G:=G) A {p,q} (fun a ha y e ny => by
    rcases sides.cover y with h|h|h
    · exact (ny h).elim
    · exact (sides.no_cross a ha y h e).elim
    · exact h) (⟨x,xa⟩ : A)
  have d := (G.induce (A:Set V)).degree_lt_card_verts (⟨x,xa⟩ : A)
  have ca : Fintype.card (A:Set V) = A.card := Fintype.card_of_finset' A (fun _ => Iff.rfl)
  rw [ca] at d
  rw [card_pair ne] at h
  change G.degree x ≤ (G.induce (A:Set V)).degree (⟨x,xa⟩ : A) + 2 at h
  omega

lemma side_lower (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (minimum : 3≤G.minDegree) : 2≤A.card ∧ G.secondSmallestDegree≤A.card+1 := by
  obtain ⟨x,hx⟩ := sides.left_nonempty
  have d := side_degree sides ne hx
  have lo := minimum.trans (G.minDegree_le_degree x)
  have two : 2≤A.card := by omega
  obtain ⟨a,aa,b,ba,ab⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  have da := side_degree sides ne aa
  have db := side_degree sides ne ba
  have pair := degree_pair (G:=G) a b ab
  exact ⟨two,by rcases pair with h|h <;> omega⟩

lemma universal_of_no_two (con : (G.induce (B:Set V)).Connected) {b : V} (bb : b∈B)
    (none : ∀y∈B,G.dist b y≠2) : ∀y∈B,y≠b → G.Adj b y := by
  intro y yb ne
  by_contra absent
  obtain ⟨r⟩ := con (⟨b,bb⟩ : B) (⟨y,yb⟩ : B)
  obtain ⟨u,v,hu,hv,uv,_⟩ := Graph189CutSides.walk_exits
    (fun z : B => z.val=b ∨ G.Adj b z.val) r (Or.inl rfl) (by
      rintro (eq|h)
      · exact ne eq
      · exact absent h)
  have bu : G.Adj b u.val := by
    rcases hu with eq|h
    · exact (hv (Or.inr (eq ▸ uv))).elim
    · exact h
  have different : b≠v.val := fun eq => hv (Or.inl eq.symm)
  have two := Graph189LowDegreeTwo.two_edges bu uv different (fun e => hv (Or.inr e))
  exact none v.val v.property two

lemma all_ports_impossible (hc : G.Connected) (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (large : 3*G.secondSmallestDegree+3≤Fintype.card V)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (edge : G.Adj p q)
    (minimum : 3≤G.minDegree) (conB : (G.induce (B:Set V)).Connected)
    (all : ∀a∈A,G.Adj a p ∧ G.Adj a q)
    (free : ∀b∈B,¬(G.Adj b p ∧ G.Adj b q))
    {b c : V} (bb : b∈B) (cb : c∈B) (bp : G.Adj b p) (cq : G.Adj c q) : False := by
  classical
  have ne := edge.ne
  have bq : ¬G.Adj b q := fun e => free b bb ⟨bp,e⟩
  have cp : ¬G.Adj c p := fun e => free c cb ⟨e,cq⟩
  have pA : p∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have qA : q∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have bA : b∉A := fun h => Finset.disjoint_left.mp sides.apart h bb
  have cA : c∉A := fun h => Finset.disjoint_left.mp sides.apart h cb
  have qb : q≠b := fun e => Finset.disjoint_left.mp sides.right_cut bb (by simp [e])
  have pc : p≠c := fun e => Finset.disjoint_left.mp sides.right_cut cb (by simp [e])
  have bq2 := Graph189LowDegreeTwo.two_edges bp edge qb.symm bq
  have cp2 := Graph189LowDegreeTwo.two_edges cq edge.symm pc.symm cp
  have ae (x : V) (xa : x∈A) : Even (G.dist b x) := by
    rw [private_metric hc sides edge bb bp bq xa,dist_eq_one_iff_adj.mpr (all x xa).1.symm]
    decide
  have bd := quota_bonus cap A b q bA qA qb.symm (by rw [bq2]; decide)
  rw [filter_eq_self.mpr ae] at bd
  have small := (side_lower sides ne minimum).2
  have size : A.card+1=G.secondSmallestDegree := by omega
  have no_two (i j d : V) (pair : ({p,q}:Finset V)={i,j}) (ij : G.Adj i j)
      (db : d∈B) (di : G.Adj d i) (dj : ¬G.Adj d j) : ∀y∈B,G.dist d y≠2 := by
    intro y yb d2
    have s : Graph189CutSides.CutSides G A B {i,j} := pair ▸ sides
    have jA : j∉A := fun h => Finset.disjoint_left.mp s.left_cut h (by simp)
    have dA : d∉A := fun h => Finset.disjoint_left.mp sides.apart h db
    have yA : y∉A := fun h => Finset.disjoint_left.mp sides.apart h yb
    have jB : j∉B := fun h => Finset.disjoint_left.mp s.right_cut h (by simp)
    have jd : j≠d := fun e => jB (e ▸ db)
    have jy : j≠y := fun e => jB (e ▸ yb)
    have dy : d≠y := fun e => by rw [e,SimpleGraph.dist_self] at d2; omega
    have dj2 := Graph189LowDegreeTwo.two_edges di ij jd.symm dj
    have dt : d∉insert j A := by simp [dA,jd.symm]
    have yt : y∉insert j A := by simp [yA,jy.symm]
    have eb (x : V) (xt : x∈insert j A) : Even (G.dist d x) := by
      rcases mem_insert.mp xt with rfl|xa
      · rw [dj2]; decide
      · have xi : G.Adj x i := by
          have hi : i∈({p,q}:Finset V) := by rw [pair]; simp
          rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
          · exact (all x xa).1
          · exact (all x xa).2
        rw [private_metric hc s ij db di dj xa,dist_eq_one_iff_adj.mpr xi.symm]
        decide
    have q := quota_bonus cap (insert j A) d y dt yt dy (by rw [d2]; decide)
    rw [filter_eq_self.mpr eb,card_insert_of_notMem jA] at q
    omega
  have bu := universal_of_no_two conB bb (no_two p q b rfl edge bb bp bq)
  have cu := universal_of_no_two conB cb (no_two q p c (Finset.pair_comm _ _) edge.symm cb cq cp)
  have pB : p∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have qB : q∉B := fun h => Finset.disjoint_left.mp sides.right_cut h (by simp)
  have cover := two_cover B p q (by
    intro y yb
    by_cases py : G.Adj p y
    · have qy : ¬G.Adj q y := fun e => free y yb ⟨py.symm,e.symm⟩
      have yc : y≠c := fun e => qy (e.symm ▸ cq.symm)
      have qne : q≠y := fun e => qB (e ▸ yb)
      right
      rw [Graph189LowDegreeTwo.two_edges cq.symm (cu y yb yc) qne qy]
      decide
    · have ybne : y≠b := fun e => py (e.symm ▸ bp.symm)
      have pne : p≠y := fun e => pB (e ▸ yb)
      left
      rw [Graph189LowDegreeTwo.two_edges bp.symm (bu y yb ybne) pne py]
      decide)
  have hp := Graph189TwofoldCover.outside_quota cap B pB
  have hq := Graph189TwofoldCover.outside_quota cap B qB
  have count := total sides ne
  omega

lemma right_small (hc : G.Connected) (cap : ∀v,G.distEven v≤G.secondSmallestDegree+1)
    (sides : Graph189CutSides.CutSides G A B {p,q}) (ne : p≠q)
    (smaller : ∀T : Finset V,T.card<2 → (G.induce {u : V | u∉T}).Connected)
    (conA : (G.induce (A:Set V)).Connected)
    (common : ∀a∈A,(G.Adj a p ∨ G.Adj a q) → G.Adj a p ∧ G.Adj a q)
    {r : V} (ra : r∈A) (rp : G.Adj r p) (rq : G.Adj r q)
    (nonport : ∃x∈A,¬G.Adj x p ∧ ¬G.Adj x q) : B.card+2≤2*G.secondSmallestDegree := by
  classical
  obtain ⟨z,za,zp,zq⟩ := nonport
  obtain ⟨walk⟩ := conA (⟨r,ra⟩ : A) (⟨z,za⟩ : A)
  obtain ⟨u,v,pu,vp,uv,_⟩ := Graph189CutSides.walk_exits
    (fun x : A => G.Adj p x.val) walk rp.symm (fun h => zp h.symm)
  have up : G.Adj u.val p := pu.symm
  have uq : G.Adj u.val q := (common u.val u.property (Or.inl up)).2
  have vq : ¬G.Adj q v.val := fun e => vp (common v.val v.property (Or.inr e.symm)).1.symm
  have pv : p≠v.val := fun eq => Finset.disjoint_left.mp sides.left_cut v.property (by simp [eq])
  have qv : q≠v.val := fun eq => Finset.disjoint_left.mp sides.left_cut v.property (by simp [eq])
  have pv2 : G.dist p v.val=2 := Graph189LowDegreeTwo.two_edges pu (show G.Adj u.val v.val from uv) pv vp
  have qv2 : G.dist q v.val=2 := Graph189LowDegreeTwo.two_edges uq.symm (show G.Adj u.val v.val from uv) qv vq
  have bound := Graph189BoundaryDebit.even_quota hc sides
    (fun T h => smaller T (by simpa [ne] using h)) cap (Subset.rfl : B⊆B) v.property
  have sup : Graph189PortLabels.support G {p,q} v.val=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,vt⟩ := mem_filter.mp ht
    rcases (show t=p ∨ t=q by simpa using ht) with rfl|rfl
    · exact vp vt.symm
    · exact vq vt.symm
  rw [sup,card_empty,card_pair ne] at bound
  have rout : r∉B := fun h => Finset.disjoint_left.mp sides.apart ra h
  have qr := Graph189TwofoldCover.outside_quota cap B rout
  have coverage := two_cover (G:=G) B v.val r (by
    intro y yb
    have dv := cross_metric hc sides v.property yb
    have dr := cross_metric hc sides ra yb
    rw [G.dist_comm (u:=v.val) (v:=p),G.dist_comm (u:=v.val) (v:=q),pv2,qv2] at dv
    rw [dist_eq_one_iff_adj.mpr rp,dist_eq_one_iff_adj.mpr rq] at dr
    rw [dv,dr]
    simp only [Nat.even_iff]
    omega)
  omega

end Graph189AdjacentCut

namespace Graph189PrivateSideSmall
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem induced_degree (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = ((G.neighborFinset x.val).filter (fun y => y ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : ((G.induce (S : Set V)).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (((G.induce (S : Set V)).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨e,ys⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,ys⟩,((G.induce (S : Set V)).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e),rfl⟩
  have h := congrArg Finset.card eq
  rwa [card_map,(G.induce (S : Set V)).card_neighborFinset_eq_degree] at h

theorem retained (S : Finset V) (x : S) (t : V)
    (outside : ∀ y, G.Adj x.val y → y ∉ S → y = t) :
    G.degree x.val ≤ (G.induce (S : Set V)).degree x + 1 := by
  classical
  let N := (G.neighborFinset x.val).filter (fun y => y ∈ S)
  have sub : G.neighborFinset x.val ⊆ insert t N := by
    intro y hy
    by_cases ys : y ∈ S
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hy,ys⟩))
    · exact mem_insert.mpr (Or.inl (outside y ((G.mem_neighborFinset _ _).mp hy) ys))
  have h := (card_le_card sub).trans (card_insert_le t N)
  rw [G.card_neighborFinset_eq_degree] at h
  rw [induced_degree]
  exact h

theorem spanning_route (S : Finset V) (p q : V) (k : ℕ)
    (non : S.Nonempty) (conn : (G.induce (S : Set V)).Connected)
    (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y = p ∨ y = q)
    (no_common : ∀ x ∈ S, ¬ (G.Adj x p ∧ G.Adj x q))
    (minimum : ∀ x, 3 ≤ G.degree x)
    (pair : ∀ x y, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y)
    (size : S.card ≤ 2 * k - 2) (lo : 2 ≤ k)
    (i : V) (contact : ∃ x ∈ S, G.Adj i x) :
    ∃ a b, ∃ r : G.Walk a b,
      r.IsPath ∧ G.Adj i a ∧ (∀ v ∈ r.support, v ∈ S) ∧ S.card = r.support.length := by
  classical
  let J := G.induce (S : Set V)
  have loss (v : S) : G.degree v.val ≤ J.degree v + 1 := by
    by_cases ep : G.Adj v.val p
    · exact retained S v p (by
        intro y e outside
        rcases closed v.val v.property y e with ys | yp | yq
        · exact (outside ys).elim
        · exact yp
        · exact (no_common v.val v.property ⟨ep,yq ▸ e⟩).elim)
    · exact retained S v q (by
        intro y e outside
        rcases closed v.val v.property y e with ys | yp | yq
        · exact (outside ys).elim
        · exact (ep (yp ▸ e)).elim
        · exact yq)
  obtain ⟨z,zs,others⟩ : ∃ z ∈ S, ∀ x ∈ S, x ≠ z → k ≤ G.degree x := by
    by_cases all : ∀ x ∈ S, k ≤ G.degree x
    · obtain ⟨z,zs⟩ := non
      exact ⟨z,zs,fun x xs _ => all x xs⟩
    · push Not at all
      obtain ⟨z,zs,low⟩ := all
      exact ⟨z,zs,fun x _ ne => (pair x z ne).resolve_right (not_le.mpr low)⟩
  let z' : S := ⟨z,zs⟩
  have low : 2 ≤ J.degree z' := by
    have h := loss z'
    have h' := minimum z
    change G.degree z ≤ J.degree z' + 1 at h
    omega
  have high (v : S) (ne : v ≠ z') : Fintype.card S ≤ 2 * J.degree v := by
    have h := loss v
    have h' := others v.val v.property (fun e => ne (Subtype.ext e))
    rw [Fintype.card_coe]
    omega
  obtain ⟨x,xs,ix⟩ := contact
  let x' : S := ⟨x,xs⟩
  obtain ⟨a,C,hC⟩ := Graph189FanCycle.small_cycle z' low conn.preconnected high
  let Q := C.rotate x' (hC.mem_support x')
  have hQ : Q.IsHamiltonianCycle := hC.rotate (hC.mem_support x')
  let f := (Embedding.induce (G := G) (S : Set V)).toHom
  let r := Q.dropLast.map f
  have hr : r.IsPath := hQ.isCycle.isPath_dropLast.map Subtype.val_injective
  refine ⟨f x',_,r,hr,show G.Adj i (f x') from ix,?_,?_⟩
  · intro v hv
    rw [show r.support = Q.dropLast.support.map f from Walk.support_map _ _] at hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact w.property
  · have h := Q.length_dropLast_add_one hQ.isCycle.not_nil
    have l := hQ.length_eq
    have s := Q.dropLast.length_support
    rw [Fintype.card_coe] at l
    rw [show r.support = Q.dropLast.support.map f from Walk.support_map _ _,List.length_map]
    omega
end Graph189PrivateSideSmall

open SimpleGraph Finset

namespace Graph189AdjacentClosure
variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

lemma rooted_core (A : Finset W) (p q z : W) (k : ℕ)
    (pA : p∉A) (qA : q∉A) (ne : p≠q) (zA : z∈A)
    (cover : ∀x,x∈A ∨ x=p ∨ x=q)
    (edge : H.Adj q p) (contact : ∃a∈A,H.Adj p a)
    (order : Fintype.card W≤2*k)
    (high : ∀x∈A,x≠z → k≤H.degree x)
    (minimum : ∀x∈A,3≤H.degree x) :
    ∃L : List W,L.head?=some q ∧ L.Nodup ∧ L.IsChain H.Adj ∧ ∀x,x∈L := by
  classical
  let J := Graph189SmallRoot.marked H q
  have monoDegree (x : W) : H.degree x≤J.degree (some x) := by
    let f : W ↪ Option W := ⟨some,by intro a b h; exact Option.some.inj h⟩
    have sub : (H.neighborFinset x).map f⊆J.neighborFinset (some x) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
      exact (J.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp ha)
    have count := card_le_card sub
    simpa only [card_map,H.card_neighborFinset_eq_degree,J.card_neighborFinset_eq_degree] using count
  have finish : ∃a b,∃r : J.Walk a b,r.IsHamiltonian := by
    apply Graph189SmallRoot.trace_of_clique_extension (fun v => ∃x∈A,x≠z ∧ v=some x) k
      (by simp only [Fintype.card_option]; omega)
    · rintro v ⟨x,xa,xz,rfl⟩
      exact (high x xa xz).trans (monoDegree x)
    intro K incl clique
    let C := A.image (some : W→Option W)
    have Cmem (v : Option W) : v∈C ↔ ∃x∈A,v=some x := by
      simp only [C,mem_image]
      constructor
      · rintro ⟨x,hx,h⟩; exact ⟨x,hx,h.symm⟩
      · rintro ⟨x,hx,h⟩; exact ⟨x,hx,h.symm⟩
    have pC : some p∉C := by simpa [C] using pA
    have zC : some z∈C := mem_image_of_mem _ zA
    have Kedge {a b : W} (h : H.Adj a b) : K.Adj (some a) (some b) := incl h
    have hshape : ∃z∈C,∀ {u v},u∈C.erase z → v∈C.erase z → u≠v → K.Adj u v := by
      refine ⟨some z,zC,?_⟩
      intro u v hu hv neq
      obtain ⟨uz,uC⟩ := mem_erase.mp hu
      obtain ⟨vz,vC⟩ := mem_erase.mp hv
      obtain ⟨x,xa,rfl⟩ := (Cmem _).mp uC
      obtain ⟨y,ya,rfl⟩ := (Cmem _).mp vC
      exact clique _ _ ⟨x,xa,fun e => uz (congrArg some e),rfl⟩
        ⟨y,ya,fun e => vz (congrArg some e),rfl⟩ neq
    have htwo (u : Option W) (hu : u∈C) : ∃x∈insert (some p) C,∃y∈insert (some p) C,
        x≠y ∧ K.Adj u x ∧ K.Adj u y := by
      obtain ⟨a,aa,rfl⟩ := (Cmem _).mp hu
      let N := (H.neighborFinset a).erase q
      have nn : 2≤N.card := by
        change 2≤((H.neighborFinset a).erase q).card
        have lo := minimum a aa
        by_cases hit : q∈H.neighborFinset a
        · have e := card_erase_add_one hit
          rw [H.card_neighborFinset_eq_degree] at e
          omega
        · rw [erase_eq_of_notMem hit,H.card_neighborFinset_eq_degree]
          exact le_trans (by omega) lo
      obtain ⟨x,xN,y,yN,xy⟩ := Finset.one_lt_card.mp (show 1<N.card by omega)
      have inside (v : W) (hv : v∈N) : some v∈insert (some p) C := by
        have vq := (mem_erase.mp hv).1
        rcases cover v with va|vp|vq'
        · exact mem_insert_of_mem (mem_image_of_mem _ va)
        · simp [vp]
        · exact (vq vq').elim
      refine ⟨some x,inside x xN,some y,inside y yN,fun e => xy (Option.some.inj e),?_,?_⟩
      · exact Kedge ((H.mem_neighborFinset _ _).mp (mem_erase.mp xN).2)
      · exact Kedge ((H.mem_neighborFinset _ _).mp (mem_erase.mp yN).2)
    obtain ⟨a,aa,pa⟩ := contact
    obtain ⟨L,head,nd,chain,mem⟩ := Graph189.rootedGateCliqueList (G:=K) C pC
      ⟨some a,mem_image_of_mem _ aa,Kedge pa⟩ (Or.inr hshape) htwo
    have qout : some q∉L := by
      intro h
      rcases (mem _).mp h with eq|h
      · exact ne (Option.some.inj eq).symm
      · have : q∈A := by simpa [C] using h
        exact qA this
    have nout : (none : Option W)∉L := by simpa [C] using (mem none)
    let M := (none : Option W)::some q::L
    have nodup : M.Nodup := by simp only [M,List.nodup_cons]; exact ⟨by simp [nout],qout,nd⟩
    have links : M.IsChain K.Adj := by
      apply (chain.cons (by simpa [head] using Kedge edge)).cons
      intro v hv
      have eq : v=some q := (by simpa using hv : some q=v).symm
      subst v
      exact incl (show J.Adj none (some q) from rfl)
    have full (v : Option W) : v∈M := by
      cases v with
      | none => simp [M]
      | some v =>
        rcases cover v with va|rfl|rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((mem _).mpr (Or.inr (mem_image_of_mem _ va))))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((mem _).mpr (Or.inl rfl)))
        · simp [M]
    have nz : M≠[] := by simp [M]
    let r := Walk.ofSupport M nz links
    have supp : r.support=M := Walk.support_ofSupport nz links
    exact ⟨_,_,r,(Walk.IsPath.mk' (by rwa [supp])).isHamiltonian_of_mem (fun v => by rw [supp]; exact full v)⟩
  exact Graph189SmallRoot.rooted_of_marked_traceable finish

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B : Finset V} {p q : V}

lemma side_rooted (sides : Graph189CutSides.CutSides G A B {p,q}) (edge : G.Adj p q)
    (small : A.card+2≤2*G.secondSmallestDegree) (minimum : 3≤G.minDegree)
    (contact : ∃r∈A,G.Adj p r) :
    ∃L : List V,L.head?=some q ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀x,x∈L ↔ x∈A ∨ x=p ∨ x=q := by
  classical
  let W := insert p (insert q A)
  let H := G.induce (W:Set V)
  let p' : W := ⟨p,by simp [W]⟩
  let q' : W := ⟨q,by simp [W]⟩
  let C := A.subtype (fun x => x∈W)
  have pA : p∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have qA : q∉A := fun h => Finset.disjoint_left.mp sides.left_cut h (by simp)
  have pC : p'∉C := fun h => pA (mem_subtype.mp h)
  have qC : q'∉C := fun h => qA (mem_subtype.mp h)
  have cover (v : W) : v∈C ∨ v=p' ∨ v=q' := by
    rcases mem_insert.mp v.property with vp|vrest
    · exact Or.inr (Or.inl (Subtype.ext vp))
    rcases mem_insert.mp vrest with vq|va
    · exact Or.inr (Or.inr (Subtype.ext vq))
    · exact Or.inl (mem_subtype.mpr va)
  have same (v : W) (va : v.val∈A) : H.degree v=G.degree v.val := by
    rw [Graph189ExteriorDegreeCycle.degree_induce_filter]
    have f : (G.neighborFinset v.val).filter (fun w => w∈(W:Set V))=G.neighborFinset v.val := by
      apply filter_eq_self.mpr
      intro w hw
      have vw := (G.mem_neighborFinset _ _).mp hw
      rcases sides.cover w with wa|wb|ws
      · exact mem_insert_of_mem (mem_insert_of_mem wa)
      · exact (sides.no_cross _ va _ wb vw).elim
      · rcases (show w=p ∨ w=q by simpa using ws) with rfl|rfl <;> simp [W]
    rw [f,G.card_neighborFinset_eq_degree]
  obtain ⟨z,za,others⟩ : ∃z∈A,∀v∈A,v≠z → G.secondSmallestDegree≤G.degree v := by
    by_cases all : ∀v∈A,G.secondSmallestDegree≤G.degree v
    · obtain ⟨z,za⟩ := sides.left_nonempty
      exact ⟨z,za,fun v va _ => all v va⟩
    push Not at all
    obtain ⟨z,za,low⟩ := all
    exact ⟨z,za,fun v _ ne =>
      (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v z ne).resolve_right (not_le.mpr low)⟩
  let z' : W := ⟨z,mem_insert_of_mem (mem_insert_of_mem za)⟩
  have zC : z'∈C := mem_subtype.mpr za
  obtain ⟨r,ra,pr⟩ := contact
  let r' : W := ⟨r,mem_insert_of_mem (mem_insert_of_mem ra)⟩
  have sz : Fintype.card (W:Set V)=A.card+2 := by
    rw [Fintype.card_of_finset' W (fun _ => Iff.rfl)]
    simp [W,card_insert_of_notMem,pA,qA,edge.ne]
  have sz' : Fintype.card W=A.card+2 := by
    rw [Fintype.card_coe]
    simp [W,card_insert_of_notMem,pA,qA,edge.ne]
  obtain ⟨L,head,nd,chain,full⟩ := rooted_core (H:=H) C p' q' z' G.secondSmallestDegree pC qC
    (fun eq => edge.ne (congrArg Subtype.val eq)) zC cover edge.symm
    ⟨r',mem_subtype.mpr ra,pr⟩ (by omega)
    (fun v vc ne => by
      rw [same v (mem_subtype.mp vc)]
      exact others v.val (mem_subtype.mp vc) (fun eq => ne (Subtype.ext eq)))
    (fun v vc => by
      rw [same v (mem_subtype.mp vc)]
      exact minimum.trans (G.minDegree_le_degree v.val))
  refine ⟨L.map Subtype.val,?_,nd.map Subtype.val_injective,?_,?_⟩
  · rw [List.head?_map,head]; rfl
  · exact (List.isChain_map Subtype.val).mpr chain
  · intro x
    constructor
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      rcases mem_insert.mp v.property with h|h
      · exact Or.inr (Or.inl h)
      rcases mem_insert.mp h with h|h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · intro hx
      have w : x∈W := by rcases hx with h|rfl|rfl <;> simp_all [W]
      exact List.mem_map.mpr ⟨⟨x,w⟩,full _,rfl⟩

lemma join_side (sides : Graph189CutSides.CutSides G A B {p,q})
    (L : List V) (head : L.head?=some q) (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (all : ∀x,x∈L ↔ x∈A ∨ x=p ∨ x=q)
    (rb : ∃a b,∃r : G.Walk a b,r.IsPath ∧ G.Adj q a ∧ (∀v∈r.support,v∈B) ∧ B.card=r.support.length) :
    ∃u v,∃r : G.Walk u v,r.IsHamiltonian := by
  classical
  obtain ⟨a,b,R,hR,qa,inB,size⟩ := rb
  have ne : L≠[] := by rintro rfl; simp at head
  let P := Walk.ofSupport L ne chain
  have ps : P.support=L := Walk.support_ofSupport ne chain
  have hp : P.IsPath := Walk.IsPath.mk' (by rwa [ps])
  have start : L.head ne=q := by simpa only [List.head?_eq_some_head ne,Option.some.injEq] using head
  have adj : G.Adj (L.head ne) a := start.symm ▸ qa
  have dis : List.Disjoint P.reverse.support R.support := by
    apply List.disjoint_left.mpr
    intro x hx hy
    have lx : x∈L := by simpa [ps] using hx
    have bx := inB x hy
    rcases (all x).mp lx with ax|rfl|rfl
    · exact Finset.disjoint_left.mp sides.apart ax bx
    · exact Finset.disjoint_left.mp sides.right_cut bx (by simp)
    · exact Finset.disjoint_left.mp sides.right_cut bx (by simp)
  obtain ⟨r,hr,supp⟩ := Graph189TwoCutSingleton.joined P.reverse hp.reverse R hR adj dis
  have bfull (x : V) (xb : x∈B) : x∈R.support := by
    have sub : R.support.toFinset⊆B := fun v hv => inB v (List.mem_toFinset.mp hv)
    have equal : R.support.toFinset=B := eq_of_subset_of_card_le sub (by
      rw [List.toFinset_card_of_nodup hR.support_nodup,size])
    exact List.mem_toFinset.mp (equal.symm ▸ xb)
  refine ⟨_,_,r,hr.isHamiltonian_of_mem (fun x => ?_)⟩
  rw [supp,List.mem_append]
  rcases sides.cover x with xa|xb|xs
  · exact Or.inl (by simpa [ps] using (all x).mpr (Or.inl xa))
  · exact Or.inr (bfull x xb)
  · rcases (show x=p ∨ x=q by simpa using xs) with xp|xq
    · subst x
      exact Or.inl (by simpa [ps] using (all p).mpr (Or.inr (Or.inl rfl)))
    · subst x
      exact Or.inl (by simpa [ps] using (all q).mpr (Or.inr (Or.inr rfl)))

end Graph189AdjacentClosure

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1]
  intro V _ _ _ G _ hc point large order floor minimum conn A B p q ne raw conA conB free edge
  classical
  rcases raw with ⟨an,bn,ab,as_,bs,cover,cross⟩
  have sides : Graph189CutSides.CutSides G A B {p,q} := ⟨an,bn,ab,as_,bs,cover,cross⟩
  have cap (v : V) : G.distEven v≤G.secondSmallestDegree+1 := by simpa [Nat.add_comm] using point v
  have smaller (T : Finset V) (h : T.card<2) : (G.induce {u : V | u∉T}).Connected :=
    Graph189CutSides.connected_after_smaller_deletion T (by omega)
  have ssmall (T : Finset V) (h : T.card<({p,q}:Finset V).card) : (G.induce {u : V | u∉T}).Connected :=
    smaller T (by simpa [ne] using h)
  obtain ⟨⟨r,ra,rp⟩,b,bb,bp⟩ := sides.contacts_of_minimum ssmall (show p∈({p,q}:Finset V) by simp)
  obtain ⟨_,c,cb,cq⟩ := sides.contacts_of_minimum ssmall (show q∈({p,q}:Finset V) by simp)
  have bq : ¬G.Adj b q := fun h => free b bb ⟨bp,h⟩
  have cp : ¬G.Adj c p := fun h => free c cb ⟨h,cq⟩
  have common (a : V) (aa : a∈A) (ha : G.Adj a p ∨ G.Adj a q) : G.Adj a p ∧ G.Adj a q := by
    rcases ha with ap|aq
    · refine ⟨ap,?_⟩
      by_contra aq
      exact Graph189AdjacentCut.private_impossible hc cap order sides edge aa bb ap aq bp bq
    · refine ⟨?_,aq⟩
      by_contra ap
      have swapped : Graph189CutSides.CutSides G A B {q,p} := (Finset.pair_comm p q) ▸ sides
      exact Graph189AdjacentCut.private_impossible hc cap order swapped edge.symm aa cb aq ap cq cp
  have rq := (common r ra (Or.inl rp)).2
  have nonport : ∃x∈A,¬G.Adj x p ∧ ¬G.Adj x q := by
    by_contra no
    have all (x : V) (xa : x∈A) : G.Adj x p ∧ G.Adj x q := by
      by_cases xp : G.Adj x p
      · exact common x xa (Or.inl xp)
      by_cases xq : G.Adj x q
      · exact common x xa (Or.inr xq)
      exact (no ⟨x,xa,xp,xq⟩).elim
    exact Graph189AdjacentCut.all_ports_impossible hc cap order sides edge minimum conB all free bb cb bp cq
  have aSmall := Graph189AdjacentCut.left_small hc cap sides edge bb cb bp bq cq cp
  have bSmall := Graph189AdjacentCut.right_small hc cap sides ne smaller conA common ra rp rq nonport
  obtain ⟨L,head,nd,chain,all⟩ := Graph189AdjacentClosure.side_rooted sides edge aSmall minimum ⟨r,ra,rp.symm⟩
  have broute := Graph189PrivateSideSmall.spanning_route (G:=G) B p q G.secondSmallestDegree bn conB
    (fun x xb y xy => by
      rcases cover y with ya|yb|ys
      · exact (cross y ya x xb xy.symm).elim
      · exact Or.inl yb
      · rcases (show y=p ∨ y=q by simpa using ys) with h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    free (fun x => minimum.trans (G.minDegree_le_degree x))
    (fun x y ne => OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y ne)
    (by omega) (by omega) q ⟨c,cb,cq.symm⟩
  exact Graph189AdjacentClosure.join_side sides L head nd chain all broute
