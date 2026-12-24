import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1

/-
# Five centres and a bound on the rim length

Credit: @William7743 with OpenAI Codex.
The contraction, hit predicate and chain helpers come from @zxcipo753
in https://github.com/lefttosolve2/open-math-agents/pull/290191.

Cut three ordered rim edges. If the remaining arcs can be joined
through three different centres, reversing individual arcs as needed,
this gives a simple cycle longer by three. In particular the graph
of pairs of centres occurring in both directions is triangle-free.
Mantel's count gives 4L + 2q ≤ 3q² for L rim vertices and q centres.

With five centres we retain every spoke. A finite search bounds the
number of incidences by fourteen, while the degree hypotheses force
at least fifteen. Every bit operation and the exhaustive search are
verified by the kernel. The remaining cases distinguish disjoint
sets of feet from systems where some rim vertex has multiple spokes.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph
open OMA.S_opg_chords_of_longest_cycles
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.RimSystem OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.feet OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join
  OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.wrap from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
open scoped Classical

open Finset

/-- Each rim vertex has just one neighbour off the rim. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d →
    let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail
    6 ≤ H.card → 4*d.length + 2*H.card ≤ 3*H.card^2 →
    (↑H : Set V).PairwiseDisjoint (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.feet Q d.support.tail) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

/-- Two distinct centres share a neighbour on the rim. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d →
    let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail
    6 ≤ H.card → 4*d.length + 2*H.card ≤ 3*H.card^2 →
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ∃ r ∈ d.support.tail, Q.Adj x r ∧ Q.Adj y r) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

namespace RimTurns

theorem prefix_head {V : Type} (L : List V) (u : V) (i : ℕ) (hi : i < L.length) :
    (u :: L.take i).getLast? = some ((u::L).getD i u) := by
  have len : (u::L.take i).length = i+1 := by simp [min_eq_left hi.le]
  rw [List.getLast?_eq_getElem?,len,Nat.add_sub_cancel,
    show u::L.take i = (u::L).take (i+1) by rfl, List.getElem?_take]
  simp [List.getElem?_eq_getElem (show i < (u::L).length by simp;omega)]

theorem take_segment {V : Type} (L : List V) (u : V) {i j : ℕ} (ij : i < j) (hj : j ≤ L.length) :
    ∃ B, L.take j = L.take i ++ ((L.getD i u)::B) := by
  have hi := ij.trans_le hj
  refine ⟨(L.drop (i+1)).take (j-(i+1)),?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  have eq := List.take_add (l:=L) (i:=i+1) (j:=j-(i+1))
  rw [show i+1+(j-(i+1)) = j by omega,List.take_succ_eq_append_getElem hi,
    List.append_assoc] at eq
  exact eq

theorem put_cuts {V : Type} (L : List V) (u : V) (i j k : ℕ)
    (ij : i < j) (jk : j < k) (hk : k < L.length) :
    ∃ A B C D, L = A ++ (L.getD i u :: B) ++ (L.getD j u :: C) ++ L.getD k u :: D ∧
      (u :: A).getLast? = some ((u::L).getD i u) ∧
      (u :: (A ++ L.getD i u :: B)).getLast? = some ((u::L).getD j u) ∧
      (u :: (A ++ (L.getD i u :: B) ++ L.getD j u :: C)).getLast? = some ((u::L).getD k u) := by
  have hj := jk.trans hk
  obtain ⟨B,e1⟩ := take_segment L u ij hj.le
  obtain ⟨C,e2⟩ := take_segment L u jk hk.le
  obtain ⟨D,e3⟩ := take_segment L u hk le_rfl
  rw [List.take_length] at e3
  refine ⟨L.take i,B,C,D,?_,prefix_head L u _ (ij.trans hj),?_,?_⟩
  · rw [← e1,← e2]
    exact e3
  · rw [← e1];exact prefix_head L u _ hj
  · rw [← e1,← e2];exact prefix_head L u _ hk

theorem cyclic_step {V : Type} (L : List V) (u : V) (last : L.getLast? = some u)
    (i : ℕ) (hi : i < L.length) :
    (u::L).getD ((i+1)%L.length) u = L.getD i u := by
  by_cases endpt : i+1 = L.length
  · rw [endpt,Nat.mod_self]
    change u = _
    rw [List.getLast?_eq_getElem?,← endpt,Nat.add_sub_cancel,List.getElem?_eq_getElem hi] at last
    rw [List.getD_eq_getElem _ _ hi]
    exact (Option.some.inj last).symm
  rw [Nat.mod_eq_of_lt (by omega : i+1 < L.length),List.getD_cons_succ]

theorem labelled_rim {V : Type} [Fintype V] {Q : SimpleGraph V} {u : V}
    (d : Q.Walk u u) (packed : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d) :
    let L := d.support.tail
    let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L
    L.Nodup ∧ (u :: L).IsChain Q.Adj ∧ L.getLast? = some u ∧
    ∃ X Y : ℕ → {x // x ∈ H},
      (∀ i < L.length, X i ≠ Y i) ∧
      (∀ i < L.length, ∀ j < L.length, X i = X j → Y i = Y j → i = j) ∧
      (∀ i < L.length, X ((i+1)%L.length) = Y i) ∧
      (∀ i < L.length, Q.Adj (X i).val ((u::L).getD i u)) ∧
      ∀ i < L.length, Q.Adj (Y i).val (L.getD i u) := by
  intro L H
  obtain ⟨hs,_,hits,_⟩ := packed
  have nd : L.Nodup := hs.1.support_nodup
  have chain : (u :: L).IsChain Q.Adj := by
    rw [show u :: L = d.support from d.cons_tail_support]
    exact d.isChain_adj_support
  have len : L.length = d.length := by simp [L]
  have last : (u :: L).getLast? = some u := by
    rw [show u :: L = d.support from d.cons_tail_support,
      List.getLast?_eq_some_getLast (by simp), d.getLast_support]
  have three := hs.1.three_le_length
  have hlast : L.getLast? = some u := by
    cases he : L with
    | nil => simp [he] at len; omega
    | cons a A => simpa [he,List.getLast?_cons] using last
  have hu : u ∈ L := by
    obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [hA]
  have mem (v : V) : v ∈ d.support ↔ v ∈ L := by
    rw [show d.support = u :: L from d.cons_tail_support.symm, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hu) id, Or.inr⟩
  have cover (v : V) (hv : v ∈ L) : ∃ x : {x // x ∈ H}, Q.Adj x.val v := by
    obtain ⟨x,hx,e⟩ := hs.2.2.2.1 v ((mem v).mpr hv)
    exact ⟨⟨x,mem_filter.mpr ⟨mem_univ _,fun h => hx ((mem x).mpr h),v,e.symm⟩⟩,e.symm⟩
  have inst : Nonempty {x // x ∈ H} := ⟨(cover u hu).choose⟩
  choose! label lab using fun v hv => cover v hv
  let X := fun i => label ((u::L).getD i u)
  let Y := fun i => label (L.getD i u)
  have source (i) (hi : i < L.length) : Q.Adj (X i).val ((u::L).getD i u) := by
    apply lab
    rw [← mem,← d.cons_tail_support,List.getD_eq_getElem _ _ (by simp;omega)]
    exact List.getElem_mem _
  have target (i) (hi : i < L.length) : Q.Adj (Y i).val (L.getD i u) := by
    apply lab
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  have hit (i) (hi : i < L.length) :
      OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L (X i).val (Y i).val (L.getD i u) := by
    refine ⟨L.take i,L.drop (i+1),(u::L).getD i u,?_,prefix_head L u i hi,
      source i hi,target i hi⟩
    rw [List.getD_eq_getElem _ _ hi,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have out (i) (hi : i < L.length) :=
    hits _ (X i).property _ (Y i).property _ (hit i hi)
  refine ⟨nd,chain,hlast,X,Y,fun i h => fun e => (out i h).1 (congrArg Subtype.val e),
    ?_,?_,source,target⟩
  · intro i hi j hj ex ey
    have he := hit j hj
    rw [← ex,← ey] at he
    have same := (out i hi).2 _ he
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at same
    exact nd.getElem_inj_iff.mp same
  · intro i hi
    exact congrArg label (cyclic_step L u hlast i hi)

theorem word_positions {α : Type} {L : ℕ} (X Y : ℕ → α)
    (distinct : ∀ i < L, X i ≠ Y i)
    (unique : ∀ i < L, ∀ j < L, X i = X j → Y i = Y j → i = j) :
    ∃ p : α → α → ℕ,
      (∀ x, ¬p x x < L) ∧
      (∀ x y z w, p x y < L → p z w < L → p x y = p z w → x = z ∧ y = w) ∧
      (∀ i < L, p (X i) (Y i) = i) ∧
      ∀ x y, p x y < L → X (p x y) = x ∧ Y (p x y) = y := by
  classical
  let haveEdge (x y) := ∃ i < L, X i = x ∧ Y i = y
  let p (x y) := if h : haveEdge x y then h.choose else L
  have tags (x y) (ok : p x y < L) : X (p x y) = x ∧ Y (p x y) = y := by
    unfold p at *
    split at ok
    · rename_i h
      rw [dif_pos h]
      exact h.choose_spec.2
    omega
  refine ⟨p,?_,?_,?_,tags⟩
  · intro x h
    have t := tags x x h
    exact distinct _ h (t.1.trans t.2.symm)
  · intro x y z w h k eq
    have tag := tags x y h
    rw [eq] at tag
    exact ⟨tag.1.symm.trans (tags z w k).1,tag.2.symm.trans (tags z w k).2⟩
  intro i hi
  have h : haveEdge (X i) (Y i) := ⟨i,hi,rfl,rfl⟩
  rw [show p (X i) (Y i) = _ from dif_pos h]
  exact unique _ h.choose_spec.1 i hi h.choose_spec.2.1 h.choose_spec.2.2

/-- Orient one retained arc so that it can be joined between x and y. -/
theorem orient_arc {V : Type} {Q : SimpleGraph V} {x y : V}
    {L : List V} {a b : V} (chain : L.IsChain Q.Adj) (head : L.head? = some a)
    (last : L.getLast? = some b)
    (ends : Q.Adj x a ∧ Q.Adj y b ∨ Q.Adj x b ∧ Q.Adj y a) :
    ∃ M : List V, M.Perm L ∧ M.IsChain Q.Adj ∧
      ∃ s t, M.head? = some s ∧ M.getLast? = some t ∧ Q.Adj x s ∧ Q.Adj y t := by
  rcases ends with h|h
  · exact ⟨L,List.Perm.refl _,chain,a,b,head,last,h⟩
  exact ⟨L.reverse,List.reverse_perm _,List.isChain_reverse.mpr (chain.imp fun _ _ e => e.symm),
    b,a,by rw [List.head?_reverse,last],by rw [List.getLast?_reverse,head],h⟩

theorem splice_arcs {V : Type} {Q : SimpleGraph V} {u x y z v w t a b c : V}
    {A B C D : List V}
    (nod : (A ++ (v :: B) ++ (w :: C) ++ t :: D).Nodup)
    (chain : (u :: (A ++ (v :: B) ++ (w :: C) ++ t :: D)).IsChain Q.Adj)
    (last : (A ++ (v :: B) ++ (w :: C) ++ t :: D).getLast? = some u)
    (hx : x ∉ A ++ (v :: B) ++ (w :: C) ++ t :: D)
    (hy : y ∉ A ++ (v :: B) ++ (w :: C) ++ t :: D)
    (hz : z ∉ A ++ (v :: B) ++ (w :: C) ++ t :: D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ha : (u :: A).getLast? = some a)
    (hb : (u :: (A ++ v :: B)).getLast? = some b)
    (hc : (u :: (A ++ (v :: B) ++ w :: C)).getLast? = some c)
    (f : Q.Adj x v ∧ Q.Adj y b ∨ Q.Adj x b ∧ Q.Adj y v)
    (g : Q.Adj y w ∧ Q.Adj z c ∨ Q.Adj y c ∧ Q.Adj z w)
    (h : Q.Adj z t ∧ Q.Adj x a ∨ Q.Adj z a ∧ Q.Adj x t) :
    ∃ p : Q.Walk x x, p.IsCycle ∧
      p.length = (A ++ (v :: B) ++ (w :: C) ++ t :: D).length + 3 := by
  let M := v :: B
  let N := w :: C
  let P := (t :: D) ++ A
  have hw : (u :: (A ++ ((v :: B) ++ w :: C) ++ t :: D)).IsChain Q.Adj := by
    simpa only [List.append_assoc] using chain
  have lw : (A ++ ((v :: B) ++ w :: C) ++ t :: D).getLast? = some u := by
    simpa only [List.append_assoc] using last
  obtain ⟨pc,pa⟩ := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.wrap hw lw ha
  rw [← List.cons_append,← List.cons_append,← List.cons_append] at chain
  have mc : M.IsChain Q.Adj := chain.left_of_append.left_of_append.right_of_append
  have nc : N.IsChain Q.Adj := chain.left_of_append.right_of_append
  have mb : M.getLast? = some b := by
    rw [← List.cons_append] at hb
    simpa [M,List.getLast?_append,List.getLast?_cons] using hb
  have nn : N.getLast? = some c := by
    rw [← List.cons_append] at hc
    simpa [N,List.getLast?_append,List.getLast?_cons] using hc
  obtain ⟨U,pm,uc,i,j,ui,uj,xi,yj⟩ := orient_arc mc rfl mb f
  obtain ⟨W,pn,wc,k,l,wk,wl,yk,zl⟩ := orient_arc nc rfl nn g
  obtain ⟨Z,pp,zc,r,s,zr,zs,zr',xs⟩ := orient_arc pc rfl pa h
  have zZ := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join (A:=[z]) (by simp) zc rfl zr zr'
  have wz := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join wc zZ wl rfl zl.symm
  have kw : (W ++ z :: Z).head? = some k := by simp [List.head?_append,wk]
  have yw := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join (A:=[y]) (by simp) wz rfl kw yk
  have tour : (U ++ y :: (W ++ z :: Z)).IsChain Q.Adj :=
    OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.join uc yw uj rfl yj.symm
  have first : (U ++ y :: (W ++ z :: Z)).head? = some i := by simp [List.head?_append,ui]
  have finish : (U ++ y :: (W ++ z :: Z)).getLast? = some s := by
    simp [List.getLast?_append,List.getLast?_cons,zs]
  have perm : (U ++ y :: (W ++ z :: Z)).Perm
      (y :: z :: (A ++ (v :: B) ++ (w :: C) ++ t :: D)) := by
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply (List.perm_middle.append_left U).trans
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply (pm.append (pn.append pp)).trans
    simpa only [M,N,P,List.append_assoc] using
      (List.perm_append_comm (l₁:=M ++ N ++ t :: D) (l₂:=A))
  obtain ⟨p,ok,hp⟩ := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain tour first finish xi xs
    (perm.nodup_iff.mpr (List.nodup_cons.mpr
      ⟨fun h => (List.mem_cons.mp h).elim yz hy,List.nodup_cons.mpr ⟨hz,nod⟩⟩))
    (fun h => (List.mem_cons.mp (perm.mem_iff.mp h)).elim xy
      (fun h => (List.mem_cons.mp h).elim xz hx))
    (by rw [perm.length_eq];simp)
  rw [perm.length_eq,List.length_cons,List.length_cons] at hp
  exact ⟨p,ok,by omega⟩

theorem no_splice {V : Type} {Q : SimpleGraph V} (u : V) (L : List V)
    (H : Finset V) (outer : ∀ x ∈ H, x ∉ L)
    (nd : L.Nodup) (chain : (u :: L).IsChain Q.Adj) (last : L.getLast? = some u)
    (longest : ∀ x, ∀ p : Q.Walk x x, p.IsCycle → p.length ≤ L.length)
    (X Y : ℕ → {x // x ∈ H})
    (sx : ∀ i < L.length, Q.Adj (X i).val ((u::L).getD i u))
    (ty : ∀ i < L.length, Q.Adj (Y i).val (L.getD i u))
    (i j k : ℕ) (ij : i < j) (jk : j < k) (hk : k < L.length)
    (x y z : {r // r ∈ H}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (f : Y i = x ∧ X j = y ∨ Y i = y ∧ X j = x)
    (g : Y j = y ∧ X k = z ∨ Y j = z ∧ X k = y)
    (h : Y k = z ∧ X i = x ∨ Y k = x ∧ X i = z) : False := by
  have hj := jk.trans hk
  have hi := ij.trans hj
  obtain ⟨A,B,C,D,cut,ha,hb,hc⟩ := put_cuts L u i j k ij jk hk
  have out (r : {x // x ∈ H}) :
      r.val ∉ A ++ (L.getD i u :: B) ++ (L.getD j u :: C) ++ L.getD k u :: D := by
    rw [← cut]
    exact outer _ r.property
  rw [cut] at nd chain last
  obtain ⟨p,ok,len⟩ := splice_arcs nd chain last (out x) (out y) (out z)
    (fun e => xy (Subtype.ext e)) (fun e => xz (Subtype.ext e)) (fun e => yz (Subtype.ext e))
    ha hb hc
    (by rcases f with ⟨l,r⟩ | ⟨l,r⟩
        · left;rw [← l,← r];exact ⟨ty i hi,sx j hj⟩
        · right;rw [← l,← r];exact ⟨sx j hj,ty i hi⟩)
    (by rcases g with ⟨l,r⟩ | ⟨l,r⟩
        · left;rw [← l,← r];exact ⟨ty j hj,sx k hk⟩
        · right;rw [← l,← r];exact ⟨sx k hk,ty j hj⟩)
    (by rcases h with ⟨l,r⟩ | ⟨l,r⟩
        · left;rw [← l,← r];exact ⟨ty k hk,sx i hi⟩
        · right;rw [← l,← r];exact ⟨sx i hi,ty k hk⟩)
  rw [← cut] at len
  have done := longest _ p ok
  omega

/-- For an ordered path a to b to c the shortcut a to c must
lie outside the open circular interval between the path edges. -/
theorem no_shortcut {α : Type} {L : ℕ} (p : α → α → ℕ)
    (avoid : ∀ a b c d e f, p a b < p c d → p c d < p e f → p e f < L →
      ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      ((b = x ∧ c = y) ∨ (b = y ∧ c = x)) →
      ((d = y ∧ e = z) ∨ (d = z ∧ e = y)) →
      ((f = z ∧ a = x) ∨ (f = x ∧ a = z)) → False)
    {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : p a b < L) (v : p a c < L) (w : p b c < L) :
    ¬ (p a b < p a c ∧ p a c < p b c ∨
       p a c < p b c ∧ p b c < p a b ∨
       p b c < p a b ∧ p a b < p a c) := by
  rintro (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩)
  · exact avoid a b a c b c h k w a b c ab ac bc
      (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)
  · exact avoid a c b c a b h k u b c a bc ab.symm ac.symm
      (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  exact avoid b c a b a c h k v c a b ac.symm bc.symm ab
    (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)

theorem six_arrows {α : Type} {L : ℕ} (p : α → α → ℕ)
    (inj : ∀ x y z w, p x y < L → p z w < L → p x y = p z w → x = z ∧ y = w)
    (order : ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c →
      p a b < L → p a c < L → p b c < L →
      ¬ (p a b < p a c ∧ p a c < p b c ∨
       p a c < p b c ∧ p b c < p a b ∨
       p b c < p a b ∧ p a b < p a c))
    {x y z : α} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : p x y < L) (b : p y z < L) (c : p z x < L)
    (d : p y x < L) (e : p z y < L) (f : p x z < L) : False := by
  have first := order yz xy.symm xz.symm b d c
  have second := order xz xy yz.symm f a e
  have fourth := order xy xz yz a f b
  have fifth := order xy.symm yz xz d b f
  have sixth := order xz.symm yz.symm xy c e a
  have seventh := order yz.symm xz.symm xy.symm e c d
  have adiff (r s t u : α) (i : p r s < L) (j : p t u < L)
      (h : r ≠ t ∨ s ≠ u) : p r s ≠ p t u := by
    intro same
    obtain ⟨rfl,rfl⟩ := inj _ _ _ _ i j same
    tauto
  have hab := adiff _ _ _ _ a b (.inl xy)
  have hac := adiff _ _ _ _ a c (.inl xz)
  have had := adiff _ _ _ _ a d (.inl xy)
  have hae := adiff _ _ _ _ a e (.inl xz)
  have haf := adiff _ _ _ _ a f (.inr yz)
  have hbc := adiff _ _ _ _ b c (.inl yz)
  have hbd := adiff _ _ _ _ b d (.inr xz.symm)
  have hbe := adiff _ _ _ _ b e (.inl yz)
  have hbf := adiff _ _ _ _ b f (.inl xy.symm)
  have hcd := adiff _ _ _ _ c d (.inl yz.symm)
  have hce := adiff _ _ _ _ c e (.inr xy)
  have hcf := adiff _ _ _ _ c f (.inl xz.symm)
  have hde := adiff _ _ _ _ d e (.inl yz)
  have hdf := adiff _ _ _ _ d f (.inl xy.symm)
  have hef := adiff _ _ _ _ e f (.inl xz.symm)
  omega

/-- Mantel's bound, counting ordered adjacent pairs. -/
theorem double_bound {α : Type} [Fintype α] (N : α → Finset α)
    (symm : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (no : ∀ x y, y ∈ N x → Disjoint (N x) (N y)) :
    2*(∑ x, (N x).card) ≤ (Fintype.card α)^2 := by
  classical
  let d (x) := (N x).card
  let q := Fintype.card α
  let t := ∑ x, d x
  have edge (x) (y) (h : y ∈ N x) : d x + d y ≤ q := by
    unfold d
    rw [← card_union_of_disjoint (no x y h)]
    exact card_le_univ _
  have total : (∑ x, ∑ y ∈ N x, (d x+d y)) ≤ q*t := by
    calc
      _ ≤ ∑ x, ∑ _y ∈ N x, q := sum_le_sum fun x _ => sum_le_sum (edge x)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
        rw [← sum_mul,mul_comm]
  have swap : (∑ x, ∑ y ∈ N x, d y) = ∑ y, d y^2 := by
    have key (x) : (∑ y ∈ N x, d y) = ∑ y, if x ∈ N y then d y else 0 := by
      rw [← sum_filter]
      congr 1
      ext y
      simp [symm x y]
    simp_rw [key]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sq]
    rfl
  have direct (x) : ∑ _y ∈ N x, d x = d x ^ 2 := by
    rw [sum_const,nsmul_eq_mul,sq]
    rfl
  simp_rw [sum_add_distrib,direct] at total
  rw [swap] at total
  have sqBound : t^2 ≤ q * ∑ x, d x^2 := by
    simpa only [t,q,one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ]
      using sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1:ℕ)) d
  change 2*t ≤ q^2
  by_cases h : t = 0
  · simp [h]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h)
  nlinarith only [sqBound,Nat.mul_le_mul_left q total]

theorem table_bound {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    (p : α → α → ℕ) (absent : ∀ x, ¬p x x < L)
    (mass : (∑ y, ∑ x, if p x y < L then 1 else 0) = L)
    (no : ∀ x y z, p x y < L → p y x < L → p y z < L → p z y < L →
      p z x < L → p x z < L → False) :
    4*L + 2*Fintype.card α ≤ 3*(Fintype.card α)^2 := by
  let N (x) := univ.filter fun y => p x y < L ∧ p y x < L
  have symm (x y) : y ∈ N x ↔ x ∈ N y := by simp [N,and_comm]
  have dis (x y) (h : y ∈ N x) : Disjoint (N x) (N y) := by
    obtain ⟨a,b⟩ := (mem_filter.mp h).2
    refine disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨c,d⟩ := (mem_filter.mp h2).2
    obtain ⟨e,f⟩ := (mem_filter.mp h1).2
    exact no x y z a b c d f e
  have mantel := double_bound N symm dis
  have point (x y) :
      (if p x y < L then 1 else 0) + (if p y x < L then 1 else 0) +
        (if y = x then 1 else 0) ≤ 1 + if y ∈ N x then 1 else 0 := by
    by_cases h : y = x
    · subst y; simp [absent]
    simp only [N,mem_filter,mem_univ,true_and,if_neg h]
    split_ifs <;> omega
  have upper := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => point x y
  have card (x) : (∑ y, if y ∈ N x then 1 else 0) = (N x).card := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const]
    simp
  have rev : (∑ x, ∑ y, if p x y < L then 1 else 0) = L := sum_comm.trans mass
  simp only [sum_add_distrib,card,rev,mass,sum_ite_eq',mem_univ,if_true,sum_const,
    card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at upper
  linarith

theorem packed_bound {V : Type} [Fintype V] {Q : SimpleGraph V} {u : V} (d : Q.Walk u u)
    (packed : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d)
    (longest : ∀ x, ∀ p : Q.Walk x x, p.IsCycle → p.length ≤ d.length) :
    let q := (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail).card
    4*d.length + 2*q ≤ 3*q^2 := by
  let L := d.support.tail
  let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L
  obtain ⟨nd,chain,last,X,Y,dist,unique,_cyc,sx,ty⟩ := labelled_rim d packed
  have len : L.length = d.length := by simp [L]
  rw [← len] at longest
  have out (x : V) (hx : x ∈ H) : x ∉ L := (mem_filter.mp hx).2.1
  obtain ⟨p,absent,inj,atEdge,tags⟩ := word_positions X Y dist unique
  have cover (i) (hi : i < L.length) : ∃ x y, p x y = i := ⟨_,_,atEdge _ hi⟩
  have avoid : ∀ a b c d e f, p a b < p c d → p c d < p e f → p e f < L.length →
      ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      ((b = x ∧ c = y) ∨ (b = y ∧ c = x)) →
      ((d = y ∧ e = z) ∨ (d = z ∧ e = y)) →
      ((f = z ∧ a = x) ∨ (f = x ∧ a = z)) → False := by
    intro r s t v w a ij jk hk x y z xy xz yz first second third
    have hj := jk.trans hk
    have hi := ij.trans hj
    apply no_splice u L H out nd chain last longest X Y sx ty _ _ _ ij jk hk
      x y z xy xz yz
    · rw [(tags _ _ hi).2,(tags _ _ hj).1];exact first
    · rw [(tags _ _ hj).2,(tags _ _ hk).1];exact second
    · rw [(tags _ _ hk).2,(tags _ _ hi).1];exact third
  have count : (∑ y, ∑ x, if p x y < L.length then 1 else 0) = L.length := by
    rw [← sum_product' ]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    let A := (univ ×ˢ univ : Finset ({r // r ∈ H} × {r // r ∈ H})).filter (fun r => p r.2 r.1 < L.length)
    have paired : Set.InjOn (fun r : {r // r ∈ H} × {r // r ∈ H} => p r.2 r.1) A := by
      intro r hr s hs eq
      obtain ⟨l,u⟩ := inj _ _ _ _ (mem_filter.mp hr).2 (mem_filter.mp hs).2 eq
      exact Prod.ext u l
    have all : A.image (fun r : {r // r ∈ H} × {r // r ∈ H} => p r.2 r.1) = range L.length := by
      ext i
      constructor
      · intro h
        obtain ⟨r,hr,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (mem_filter.mp hr).2
      · intro h
        obtain ⟨x,y,eq⟩ := cover i (mem_range.mp h)
        exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨by simp,eq.trans_lt (mem_range.mp h)⟩,eq⟩
    exact (card_image_of_injOn paired).symm.trans (by rw [all,card_range])
  have triangle (x y z) (a : p x y < L.length) (b : p y x < L.length)
      (c : p y z < L.length) (e : p z y < L.length)
      (f : p z x < L.length) (h : p x z < L.length) : False := by
    have xy : x ≠ y := fun eq => absent y (eq ▸ a)
    have xz : x ≠ z := fun eq => absent z (eq ▸ h)
    have yz : y ≠ z := fun eq => absent z (eq ▸ c)
    exact six_arrows p inj (no_shortcut p avoid) xy xz yz a c f b e h
  have th := table_bound p absent count triangle
  simpa using th

/-- Number the centres in order of first appearance. Arbitrary ties
are broken using an initial enumeration of the five centres. -/
theorem first_order {α : Type} [Fintype α] (card : Fintype.card α = 5)
    (S : ℕ → Finset α) (occurs : ∀ x, ∃ i, x ∈ S i) :
    ∃ e : Fin 5 ≃ α, ∀ i : ℕ, ∀ j k : Fin 5,
      j < k → e k ∈ S i → ∃ t ≤ i, e j ∈ S t := by
  classical
  let f := Fintype.equivFinOfCardEq card
  let start (x) := Nat.find (occurs x)
  let key (x) := 5*start x + (f x).val
  have inj : Function.Injective key := by
    intro x y h
    apply f.injective
    apply Fin.ext
    unfold key at h
    omega
  have early (x) (i) (m : x ∈ S i) : start x ≤ i := Nat.find_min' (occurs x) m
  have occursAt (x) : x ∈ S (start x) := Nat.find_spec (occurs x)
  let ord : LinearOrder α := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq α card
  refine ⟨e.toEquiv,?_⟩
  intro i j k h mem
  have step : key (e j) ≤ key (e k) := e.monotone h.le
  have km : start (e k) ≤ i := early (e k) i mem
  refine ⟨start (e j),?_,occursAt (e j)⟩
  unfold key at step
  omega

theorem disjoint_bits (a b : ℕ) (ha : a < 32)
    (hm : ∀ i : Fin 5, a.testBit i.val = true → b.testBit i.val = true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases small : i < 5
  · have := hm ⟨i,small⟩
    dsimp at this
    cases e : a.testBit i <;> cases d : b.testBit i <;> simp_all
  have big : a < 2^i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) (show 5 ≤ i by omega))
  simp [Nat.testBit_eq_false_of_lt big]

theorem encoding_exists (S : Finset (Fin 5)) :
    ∃ a : Fin 32, ∀ i : Fin 5, a.val.testBit i.val = true ↔ i ∈ S := by
  revert S
  decide +kernel

theorem canonical (a : Fin 32)
    (h : ∀ i j : Fin 5, i < j → a.val.testBit j.val = true → a.val.testBit i.val = true) :
    a.val &&& (a.val+1) = 0 := by
  revert a
  decide +kernel

theorem search_tables :
    ∃ (cross rows : ℕ → ℕ → ℕ) (weight : ℕ → ℕ)
      (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      (∀ a b : ℕ, a < 32 → b < 32 → ∀ i j : Fin 5,
        (cross a b).testBit (5*i.val+j.val) = (a.testBit i.val && b.testBit j.val)) ∧
      (∀ a : ℕ, a < 32 → weight a =
        (univ.filter (fun i : Fin 5 => a.testBit i.val = true)).card) ∧
      (∀ a h : ℕ, rows a h < 32) ∧
      (∀ a h : ℕ, a < 32 → ∀ j : Fin 5, (rows a h).testBit j.val = true ↔
        ∃ i : Fin 5, a.testBit i.val = true ∧ h.testBit (5*i.val+j.val) = true) ∧
      (∀ a : ℕ, 0 < a → a < 32 → a &&& (a+1) = 0 → test 15 a a 0 0 0 0 = true) ∧
      (∀ a s w h r f, test 0 a s w h r f ≠ true) ∧
      (∀ k a s w h r f b : ℕ, test (k+1) a s w h r f = true →
        0 < b → b < 32 → (s ||| b) &&& ((s ||| b)+1) = 0 →
        b &&& rows a (f ||| h ||| 17043521) = 0 →
        w + weight a < 15 ∧
        test k b (s ||| b) (w+weight a) (h ||| cross a b) (r ||| cross b a)
          (f ||| (cross (rows a h) b |||
            cross (rows b r ||| rows b h) a ||| cross a (rows b h))) = true) := by
  let bank : List (List ℕ) := [
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
    [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30],
    [1,4,5,8,9,12,13,16,17,20,21,24,25,28,29],
    [4,8,12,16,20,24,28],
    [1,2,3,8,9,10,11,16,17,18,19,24,25,26,27],
    [2,8,10,16,18,24,26],
    [1,8,9,16,17,24,25],
    [8,16,24],
    [1,2,3,4,5,6,7,16,17,18,19,20,21,22,23],
    [2,4,6,16,18,20,22],
    [1,4,5,16,17,20,21],
    [4,16,20],
    [1,2,3,16,17,18,19],
    [2,16,18],
    [1,16,17],
    [16],
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    [2,4,6,8,10,12,14],
    [1,4,5,8,9,12,13],
    [4,8,12],
    [1,2,3,8,9,10,11],
    [2,8,10],
    [1,8,9],
    [8],
    [1,2,3,4,5,6,7],
    [2,4,6],
    [1,4,5],
    [4],
    [1,2,3],
    [2],
    [1],
    []]

  let branches (a : ℕ) := bank.getD a []

  let cross (a b : ℕ) : ℕ :=
    ((0x84210c21082108030840084010c20082100030800080210c01082008030040080010c000820000300000042108210801080208400040108200801000208000002108010800080200400000108000800000200000 >>> (21*a)) &&& 2097151)*b

  let rows (a h : ℕ) : ℕ :=
    let w := cross a 31 &&& h
    (w ||| (w >>> 5) ||| (w >>> 10) ||| (w >>> 15) ||| (w >>> 20)) &&& 31

  let countBits (a : ℕ) : ℕ := (0xb238da8da6918da691691448 >>> (3*a)) &&& 7

  let extra (a b h r : ℕ) : ℕ :=
    let x := rows a h
    let y := rows b r
    let z := rows b h
    cross x b ||| cross (y ||| z) a ||| cross a z

  let checkTree (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ _ => false) (fun _ go a seen w h r f =>
      let banned := rows a (f ||| h ||| 17043521)
      let wt := w + countBits a
      (branches banned).all fun b =>
        let u := seen ||| b
        if (u &&& (u+1)) != 0 then true
        else if 15 ≤ wt then false
        else go b u wt (h ||| cross a b) (r ||| cross b a) (f ||| extra a b h r)) fuel
  have dots : ∀ a b : Fin 32, ∀ i j : Fin 5, (cross a.val b.val).testBit (5*i.val+j.val) =
      (a.val.testBit i.val && b.val.testBit j.val) := by decide +kernel
  have weights : ∀ a : Fin 32, countBits a.val =
      (univ.filter fun i : Fin 5 => a.val.testBit i.val = true).card := by decide +kernel
  have small (a h : ℕ) : rows a h < 32 :=
    lt_of_le_of_lt Nat.and_le_right (by decide : 31 < 32)
  refine ⟨cross,rows,countBits,checkTree,fun a b l u => dots ⟨a,l⟩ ⟨b,u⟩,
    fun a l => weights ⟨a,l⟩,small,?_,?_,?_,?_⟩
  · intro a h ha j
    have on (i : Fin 5) : (cross a 31).testBit (5*i.val+j.val) = a.testBit i.val := by
      have one : ∀ t : Fin 5, (31:ℕ).testBit t.val = true := by decide
      simpa [one] using dots ⟨a,ha⟩ ⟨31,by decide⟩ i j
    have one : (31:ℕ).testBit j.val = true := by exact (show ∀ t : Fin 5, (31:ℕ).testBit t.val = true by decide) j
    simp only [rows,Nat.testBit_and,one,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftRight,
      Bool.or_eq_true,Bool.and_eq_true]
    have cv : ∀ F : Fin 5 → Prop, (∃ i, F i) ↔ F 0 ∨ F 1 ∨ F 2 ∨ F 3 ∨ F 4 := by
      intro F
      constructor
      · rintro ⟨i,hi⟩
        fin_cases i <;> tauto
      · rintro (l|l|l|l|l)
        · exact ⟨0,l⟩
        · exact ⟨1,l⟩
        · exact ⟨2,l⟩
        · exact ⟨3,l⟩
        exact ⟨4,l⟩
    rw [cv]
    simp only [← on,or_assoc]
    simp only [Fin.val_zero,mul_zero,zero_add]
    rfl
  · intro a ha hb lo
    have choices : ∀ v : Fin 32, 0 < v.val → v.val &&& (v.val+1) = 0 →
        v.val = 1 ∨ v.val = 3 ∨ v.val = 7 ∨ v.val = 15 ∨ v.val = 31 := by decide
    rcases choices ⟨a,hb⟩ ha lo with e|e|e|e|e <;>
      change a = _ at e <;> subst a <;> decide +kernel
  · intro a s w h r f
    exact Bool.false_ne_true
  · intro k a s w h r f b ok pb hb seen valid
    have cover : ∀ m l : Fin 32, 0 < l.val → l.val &&& m.val = 0 →
        l.val ∈ branches m.val := by decide +kernel
    have mem : b ∈ branches (rows a (f ||| h ||| 17043521)) :=
      cover ⟨_,small _ _⟩ ⟨b,hb⟩ pb valid
    have test := List.all_eq_true.mp ok b mem
    simp only [seen,bne_self_eq_false, Bool.false_eq_true,if_false] at test
    split at test
    · contradiction
    rename_i lt
    exact ⟨by omega,test⟩

theorem preserve_ban (cross rows : ℕ → ℕ → ℕ)
    (cc : ∀ a b : ℕ, a < 32 → b < 32 → ∀ i j : Fin 5,
        (cross a b).testBit (5*i.val+j.val) = (a.testBit i.val && b.testBit j.val))
    (small : ∀ a h, rows a h < 32)
    (rr : ∀ a h : ℕ, a < 32 → ∀ j : Fin 5, (rows a h).testBit j.val = true ↔
        ∃ i : Fin 5, a.testBit i.val = true ∧ h.testBit (5*i.val+j.val) = true)
    (P : ℕ → Fin 5 → Fin 5 → Prop) (L : ℕ)
    (no : ∀ i j k, i < j → j < k → k < L → ∀ x y z, P k x y →
      ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
         (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z)))
    (a b h r f j : ℕ) (ha : a < 32) (hb : b < 32)
    (now : ∀ x y : Fin 5, a.testBit x.val = true → b.testBit y.val = true → P j x y)
    (hist : ∀ x y : Fin 5, h.testBit (5*x.val+y.val) = true → ∃ i < j, P i x y)
    (rev : ∀ x y : Fin 5, r.testBit (5*x.val+y.val) = true → ∃ i < j, P i y x)
    (safe : ∀ k, j ≤ k → k < L → ∀ x y : Fin 5, P k x y →
      f.testBit (5*x.val+y.val) ≠ true) :
    ∀ k, j+1 ≤ k → k < L → ∀ x y : Fin 5, P k x y →
      (f ||| (cross (rows a h) b ||| cross (rows b r ||| rows b h) a |||
        cross a (rows b h))).testBit (5*x.val+y.val) ≠ true := by
  intro k jk hk x y last bad
  have cap : rows b r ||| rows b h < 32 :=
    Nat.or_lt_two_pow (n:=5) (small _ _) (small _ _)
  simp only [Nat.testBit_or,Bool.or_eq_true] at bad
  rcases bad with old | ((left|middle)|right)
  · exact safe k (by omega) hk x y last old
  · rw [cc _ _ (small _ _) hb x y,Bool.and_eq_true] at left
    obtain ⟨z,az,prev⟩ := (rr _ _ ha x).mp left.1
    obtain ⟨i,ij,histx⟩ := hist z x prev
    exact no i j k ij jk hk x y z last (.inl ⟨histx,now z y az left.2⟩)
  · rw [cc _ _ cap ha x y,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at middle
    rcases middle with ⟨old|old,ay⟩
    · obtain ⟨z,bz,prev⟩ := (rr _ _ hb x).mp old
      obtain ⟨i,ij,px⟩ := rev z x prev
      exact no i j k ij jk hk x y z last (.inr (.inl ⟨px,now y z ay bz⟩))
    · obtain ⟨z,bz,prev⟩ := (rr _ _ hb x).mp old
      obtain ⟨i,ij,px⟩ := hist z x prev
      exact no i j k ij jk hk x y z last (.inr (.inr (.inl ⟨px,now y z ay bz⟩)))
  · rw [cc _ _ ha (small _ _) x y,Bool.and_eq_true] at right
    obtain ⟨z,bz,prev⟩ := (rr _ _ hb y).mp right.2
    obtain ⟨i,ij,py⟩ := hist z y prev
    exact no i j k ij jk hk x y z last (.inr (.inr (.inr ⟨py,now x z right.1 bz⟩)))

theorem admissible_mask (rows : ℕ → ℕ → ℕ)
    (rr : ∀ a h : ℕ, a < 32 → ∀ j : Fin 5, (rows a h).testBit j.val = true ↔
        ∃ i : Fin 5, a.testBit i.val = true ∧ h.testBit (5*i.val+j.val) = true)
    (P : ℕ → Fin 5 → Fin 5 → Prop) (j : ℕ)
    (unique : ∀ i < j, ∀ x y, P i x y → P j x y → False)
    (sep : ∀ x y, P j x y → x ≠ y)
    (a b h f : ℕ) (ha : a < 32) (hb : b < 32)
    (now : ∀ x y : Fin 5, a.testBit x.val = true → b.testBit y.val = true → P j x y)
    (hist : ∀ x y : Fin 5, h.testBit (5*x.val+y.val) = true → ∃ i < j, P i x y)
    (safe : ∀ x y : Fin 5, P j x y → f.testBit (5*x.val+y.val) ≠ true) :
    b &&& rows a (f ||| h ||| 17043521) = 0 := by
  have diag : ∀ x y : Fin 5, (17043521:ℕ).testBit (5*x.val+y.val) = true → x = y := by
    decide +kernel
  apply disjoint_bits _ _ hb
  intro y hy bad
  obtain ⟨x,hx,bb⟩ := (rr _ _ ha y).mp bad
  have atj := now _ _ hx hy
  simp only [Nat.testBit_or,Bool.or_eq_true] at bb
  rcases bb with (e|e)|e
  · exact safe x y atj e
  · obtain ⟨i,ij,p⟩ := hist _ _ e
    exact unique i ij x y p atj
  · exact sep x y atj (diag _ _ e)

theorem record_step (cross : ℕ → ℕ → ℕ)
    (cc : ∀ a b : ℕ, a < 32 → b < 32 → ∀ i j : Fin 5,
        (cross a b).testBit (5*i.val+j.val) = (a.testBit i.val && b.testBit j.val))
    (P : ℕ → Fin 5 → Fin 5 → Prop) (j : ℕ)
    (a b h : ℕ) (ha : a < 32) (hb : b < 32)
    (now : ∀ x y : Fin 5, a.testBit x.val = true → b.testBit y.val = true → P j x y)
    (hist : ∀ x y : Fin 5, h.testBit (5*x.val+y.val) = true → ∃ i < j, P i x y) :
    ∀ x y : Fin 5, (h ||| cross a b).testBit (5*x.val+y.val) = true → ∃ i < j+1, P i x y := by
  intro x y hit
  rw [Nat.testBit_or,Bool.or_eq_true,cc _ _ ha hb x y,Bool.and_eq_true] at hit
  rcases hit with e|⟨l,r⟩
  · obtain ⟨i,ij,p⟩ := hist _ _ e
    exact ⟨i,by omega,p⟩
  exact ⟨j,Nat.lt_succ_self _,now x y l r⟩

/-- If no loop, repeated transition or three-cut reconnection
occurs, the total number of incidences on a five-centre path is at most 14.
The final position in S is an extra endpoint and has no weight. -/
theorem five_path (L : ℕ) (S : ℕ → Finset (Fin 5))
    (live : ∀ i ≤ L, (S i).Nonempty)
    (ordered : ∀ i : ℕ, ∀ x y : Fin 5, x < y → y ∈ S i → ∃ t ≤ i, x ∈ S t)
    (P : ℕ → Fin 5 → Fin 5 → Prop)
    (now : ∀ i < L, ∀ x y, x ∈ S i → y ∈ S (i+1) → P i x y)
    (unique : ∀ i j, i < j → j < L → ∀ x y, P i x y → P j x y → False)
    (sep : ∀ i < L, ∀ x y, P i x y → x ≠ y)
    (no : ∀ i j k, i < j → j < k → k < L → ∀ x y z, P k x y →
      ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
         (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z))) :
    (∑ i ∈ range L, (S i).card) < 15 := by
  obtain ⟨cross,rows,weight,test,cc,weights,small,rr,roots,base,step⟩ := search_tables
  choose enc spec using fun i => encoding_exists (S i)
  let A (i) := (enc i).val
  have bound (i) : A i < 32 := (enc i).isLt
  have spec' (i) (x : Fin 5) : (A i).testBit x.val = true ↔ x ∈ S i := spec i x
  have pos (i) (hi : i ≤ L) : 0 < A i := by
    obtain ⟨x,hx⟩ := live i hi
    have one := (spec' i x).mpr hx
    by_contra! bad
    rw [show A i = 0 by omega,Nat.zero_testBit] at one
    contradiction
  have wt (i) : weight (A i) = (S i).card := by
    rw [weights _ (bound i)]
    congr 1
    ext j
    simp [spec']
  have normal (i s : ℕ) (bs : s < 32)
      (vis : ∀ x : Fin 5, s.testBit x.val = true ↔ ∃ t ≤ i, x ∈ S t) :
      s &&& (s+1) = 0 := by
    apply canonical ⟨s,bs⟩
    intro x y xy seen
    obtain ⟨t,ti,hy⟩ := (vis y).mp seen
    obtain ⟨u,ut,hx⟩ := ordered t x y xy hy
    exact (vis x).mpr ⟨u,ut.trans ti,hx⟩
  have sound (fuel i s w h r f : ℕ) (il : i ≤ L) (bs : s < 32)
      (vis : ∀ x : Fin 5, s.testBit x.val = true ↔ ∃ t ≤ i, x ∈ S t)
      (cost : w = ∑ j ∈ range i, (S j).card) (lw : w < 15)
      (hist : ∀ x y : Fin 5, h.testBit (5*x.val+y.val) = true → ∃ j < i, P j x y)
      (rev : ∀ x y : Fin 5, r.testBit (5*x.val+y.val) = true → ∃ j < i, P j y x)
      (safe : ∀ k, i ≤ k → k < L → ∀ x y : Fin 5, P k x y → f.testBit (5*x.val+y.val) ≠ true)
      (ok : test fuel (A i) s w h r f = true) :
      (∑ j ∈ range L, (S j).card) < 15 := by
    induction fuel generalizing i s w h r f with
    | zero => exact (base _ _ _ _ _ _ ok).elim
    | succ k ih =>
      by_cases eq : i = L
      · subst i
        exact cost ▸ lw
      have li : i < L := by omega
      have nxt (x y : Fin 5) (hx : (A i).testBit x.val = true)
          (hy : (A (i+1)).testBit y.val = true) : P i x y :=
        now i li x y ((spec' _ _).mp hx) ((spec' _ _).mp hy)
      have bn : s ||| A (i+1) < 32 := Nat.or_lt_two_pow (n:=5) bs (bound _)
      have joined (x : Fin 5) :
          (s ||| A (i+1)).testBit x.val = true ↔ ∃ t ≤ i+1, x ∈ S t := by
        rw [Nat.testBit_or,Bool.or_eq_true,vis,spec']
        constructor
        · rintro (⟨t,ti,ht⟩|h)
          · exact ⟨t,by omega,ht⟩
          exact ⟨_,le_rfl,h⟩
        rintro ⟨t,ti,ht⟩
        rcases Nat.eq_or_lt_of_le ti with rfl|lt
        · exact .inr ht
        exact .inl ⟨t,by omega,ht⟩
      have legal := admissible_mask rows rr P i (fun j hj => unique j i hj li)
        (sep i li) _ _ _ _ (bound i) (bound (i+1)) nxt hist (safe i le_rfl li)
      obtain ⟨budget,checked⟩ := step _ _ _ _ _ _ _ _ ok (pos _ li)
        (bound _) (normal _ _ bn joined) legal
      exact ih (i+1) _ _ _ _ _ li bn joined (by rw [sum_range_succ,wt,cost]) budget
        (record_step cross cc P i _ _ _ (bound _) (bound _) nxt hist)
        (record_step cross cc (fun j x y => P j y x) i _ _ _ (bound _) (bound _)
          (fun x y hx hy => nxt y x hy hx) rev)
        (preserve_ban cross rows cc small rr P L no _ _ _ _ _ i
          (bound _) (bound _) nxt hist rev safe) checked
  have initial (x : Fin 5) : (A 0).testBit x.val = true ↔ ∃ t ≤ 0, x ∈ S t := by
    simp [spec']
  exact sound 15 0 (A 0) 0 0 0 0 (Nat.zero_le _) (bound 0) initial (by simp) (by decide)
    (by simp) (by simp) (by simp)
    (roots _ (pos _ (Nat.zero_le _)) (bound 0) (normal 0 _ (bound _) initial))

theorem five_abstract {α : Type} [Fintype α] (card : Fintype.card α = 5)
    (L : ℕ) (s : ℕ → Finset α)
    (live : ∀ i ≤ L, (s i).Nonempty)
    (all : ∀ x, ∃ i, x ∈ s i)
    (P : ℕ → α → α → Prop)
    (now : ∀ i < L, ∀ x y, x ∈ s i → y ∈ s (i+1) → P i x y)
    (unique : ∀ i j, i < j → j < L → ∀ x y, P i x y → P j x y → False)
    (sep : ∀ i < L, ∀ x y, P i x y → x ≠ y)
    (no : ∀ i j k, i < j → j < k → k < L → ∀ x y z, P k x y →
      ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
         (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z))) :
    (∑ i ∈ range L, (s i).card) < 15 := by
  classical
  obtain ⟨e,he⟩ := first_order card s all
  let S (i) := univ.filter fun j => e j ∈ s i
  have spec (i j) : j ∈ S i ↔ e j ∈ s i := by simp [S]
  have eq (i) : (S i).card = (s i).card := by
    apply card_bij (fun j _ => e j)
    · exact fun j h => (spec i j).mp h
    · exact fun _ _ _ _ h => e.injective h
    intro x hx
    exact ⟨e.symm x,(spec _ _).mpr (by simpa),e.apply_symm_apply _⟩
  have alive (i : ℕ) (hi : i ≤ L) : (S i).Nonempty :=
    card_pos.mp ((card_pos.mpr (live i hi)).trans_eq (eq i).symm)
  have early (i : ℕ) (x y : Fin 5) (lt : x < y) (hy : y ∈ S i) :
      ∃ t ≤ i, x ∈ S t := by
    simp only [spec]
    exact he i x y lt ((spec _ _).mp hy)
  simp_rw [← eq]
  exact five_path L S alive early (fun i x y => P i (e x) (e y))
    (fun i hi x y hx hy => now i hi _ _ ((spec _ _).mp hx) ((spec _ _).mp hy))
    (fun i j ij jl x y => unique i j ij jl (e x) (e y))
    (fun i hi x y h xy => sep i hi _ _ h (congrArg e xy))
    (fun i j k ij jk kl x y z => no i j k ij jk kl (e x) (e y) (e z))

theorem tally {V α : Type} [Fintype α] [DecidableEq V] (L : List V) (u : V)
    (nd : L.Nodup) (last : L.getLast? = some u)
    (P : α → V → Prop) [∀ x v, Decidable (P x v)] :
    (∑ i ∈ range L.length, (univ.filter (fun x : α => P x ((u :: L).getD i u))).card)
      = ∑ x : α, (L.toFinset.filter (P x)).card := by
  let g (v : V) := (univ.filter fun x : α => P x v).card
  have eq : (∑ i ∈ range L.length, g ((u::L).getD i u)) =
      ∑ i ∈ range L.length, g (L.getD i u) := by
    have e := sum_range_succ' (fun i => g ((u::L).getD i u)) L.length
    have tail : (u::L).getD L.length u = u := by
      obtain ⟨W,rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp [List.getD_eq_getElem?_getD]
    rw [sum_range_succ,tail] at e
    simp only [List.getD_cons_succ,List.getD_cons_zero] at e
    exact Nat.add_right_cancel e
  rw [show (∑ i ∈ range L.length, (univ.filter (fun x : α => P x ((u :: L).getD i u))).card)
      = ∑ i ∈ range L.length, g (L.getD i u) from eq]
  have tr : (∑ i ∈ range L.length, g (L.getD i u)) = ∑ v ∈ L.toFinset, g v := by
    apply sum_bij (fun i _ => L.getD i u)
    · intro i hi
      rw [List.getD_eq_getElem _ _ (mem_range.mp hi),List.mem_toFinset]
      exact List.getElem_mem _
    · intro i hi j hj h
      rw [List.getD_eq_getElem _ _ (mem_range.mp hi),List.getD_eq_getElem _ _ (mem_range.mp hj)] at h
      exact nd.getElem_inj_iff.mp h
    · intro v hv
      obtain ⟨i,lt,vv⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      exact ⟨i,mem_range.mpr lt,by rw [List.getD_eq_getElem _ _ lt];exact vv⟩
    exact fun _ _ => rfl
  rw [tr]
  simp only [g,Finset.card_filter]
  exact sum_comm

theorem local_obstruction {V : Type} {Q : SimpleGraph V} (u : V) (L : List V)
    (H : Finset V) (outer : ∀ x ∈ H, x ∉ L)
    (nd : L.Nodup) (chain : (u :: L).IsChain Q.Adj) (last : L.getLast? = some u)
    (longest : ∀ x, ∀ p : Q.Walk x x, p.IsCycle → p.length ≤ L.length)
    (P : ℕ → {x // x ∈ H} → {x // x ∈ H} → Prop)
    (link : ∀ i < L.length, ∀ a b, P i a b →
      Q.Adj a.val ((u::L).getD i u) ∧ Q.Adj b.val (L.getD i u))
    (sep : ∀ i < L.length, ∀ a b, P i a b → a ≠ b)
    (i j k : ℕ) (ij : i < j) (jk : j < k) (hk : k < L.length)
    (x y z : {r // r ∈ H}) (late : P k x y) :
    ¬ ((P i z x ∧ P j z y) ∨ (P i x z ∧ P j y z) ∨
      (P i z x ∧ P j y z) ∨ (P i z y ∧ P j x z)) := by
  have hj := jk.trans hk
  have hi := ij.trans hj
  obtain ⟨A,B,C,D,cut,ha,hb,hc⟩ := put_cuts L u i j k ij jk hk
  have out (r : {x // x ∈ H}) :
      r.val ∉ A ++ (L.getD i u :: B) ++ (L.getD j u :: C) ++ L.getD k u :: D := by
    rw [← cut]
    exact outer _ r.property
  rw [cut] at nd chain last
  have forbid (r s t : {r // r ∈ H}) (a : r ≠ s) (b : r ≠ t) (c : s ≠ t)
      (fg : Q.Adj r.val (L.getD i u) ∧ Q.Adj s.val ((u::L).getD j u) ∨
        Q.Adj r.val ((u::L).getD j u) ∧ Q.Adj s.val (L.getD i u))
      (gh : Q.Adj s.val (L.getD j u) ∧ Q.Adj t.val ((u::L).getD k u) ∨
        Q.Adj s.val ((u::L).getD k u) ∧ Q.Adj t.val (L.getD j u))
      (hf : Q.Adj t.val (L.getD k u) ∧ Q.Adj r.val ((u::L).getD i u) ∨
        Q.Adj t.val ((u::L).getD i u) ∧ Q.Adj r.val (L.getD k u)) : False := by
    obtain ⟨p,ok,len⟩ := splice_arcs nd chain last (out r) (out s) (out t)
      (fun e => a (Subtype.ext e)) (fun e => b (Subtype.ext e)) (fun e => c (Subtype.ext e))
      ha hb hc fg gh hf
    rw [← cut] at len
    have done := longest _ p ok
    omega
  have xy := sep k hk _ _ late
  obtain ⟨kx,ky⟩ := link k hk _ _ late
  rintro (⟨q,r⟩|⟨q,r⟩|⟨q,r⟩|⟨q,r⟩)
  · exact forbid z x y (sep i hi _ _ q) (sep j hj _ _ r) xy
      (.inr ⟨(link j hj _ _ r).1,(link i hi _ _ q).2⟩)
      (.inr ⟨kx,(link j hj _ _ r).2⟩) (.inl ⟨ky,(link i hi _ _ q).1⟩)
  · exact forbid y z x (sep j hj _ _ r) xy.symm (sep i hi _ _ q).symm
      (.inr ⟨(link j hj _ _ r).1,(link i hi _ _ q).2⟩)
      (.inl ⟨(link j hj _ _ r).2,kx⟩) (.inr ⟨(link i hi _ _ q).1,ky⟩)
  · exact forbid y x z xy.symm (sep j hj _ _ r) (sep i hi _ _ q).symm
      (.inr ⟨(link j hj _ _ r).1,(link i hi _ _ q).2⟩)
      (.inr ⟨kx,(link j hj _ _ r).2⟩) (.inr ⟨(link i hi _ _ q).1,ky⟩)
  · exact forbid y x z xy.symm (sep i hi _ _ q).symm (sep j hj _ _ r)
      (.inl ⟨(link i hi _ _ q).2,(link j hj _ _ r).1⟩)
      (.inr ⟨kx,(link j hj _ _ r).2⟩) (.inr ⟨(link i hi _ _ q).1,ky⟩)

/-- The five-centre case allows vertices lying on several spokes.
The tail gives a path of L transitions. The incidence total is at
least 15, which contradicts the finite path bound. -/
theorem five_centres {V : Type} [Fintype V] {Q : SimpleGraph V} {u : V}
    (d : Q.Walk u u) (packed : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d)
    (five : (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail).card = 5)
    (longest : ∀ x, ∀ p : Q.Walk x x, p.IsCycle → p.length ≤ d.length) : False := by
  let L := d.support.tail
  let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L
  let α := {x // x ∈ H}
  let tag (x : α) (v : V) := Q.Adj x.val v
  let s (i : ℕ) := univ.filter fun x : α => tag x ((u::L).getD i u)
  obtain ⟨hs,feet,hits,_⟩ := packed
  have nd : L.Nodup := hs.1.support_nodup
  have chain : (u :: L).IsChain Q.Adj := by
    rw [show u :: L = d.support from d.cons_tail_support]
    exact d.isChain_adj_support
  have len : L.length = d.length := by simp [L]
  have last : (u :: L).getLast? = some u := by
    rw [show u :: L = d.support from d.cons_tail_support,
      List.getLast?_eq_some_getLast (by simp), d.getLast_support]
  have three := hs.1.three_le_length
  have hlast : L.getLast? = some u := by
    cases he : L with
    | nil => simp [he] at len; omega
    | cons a A => simpa [he,List.getLast?_cons] using last
  have hu : u ∈ L := by
    obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [hA]
  have mem (v : V) : v ∈ d.support ↔ v ∈ L := by
    rw [show d.support = u :: L from d.cons_tail_support.symm, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hu) id, Or.inr⟩
  have cover (v : V) (hv : v ∈ L) : ∃ x : {x // x ∈ H}, Q.Adj x.val v := by
    obtain ⟨x,hx,e⟩ := hs.2.2.2.1 v ((mem v).mpr hv)
    exact ⟨⟨x,mem_filter.mpr ⟨mem_univ _,fun h => hx ((mem x).mpr h),v,e.symm⟩⟩,e.symm⟩
  have live (i) (hi : i ≤ L.length) : (s i).Nonempty := by
    have v : (u::L).getD i u ∈ L := by
      rw [← mem,← d.cons_tail_support,List.getD_eq_getElem _ _ (by simp;omega)]
      exact List.getElem_mem _
    obtain ⟨x,hx⟩ := cover _ v
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have threefeet (x : α) : 3 ≤ (L.toFinset.filter (tag x)).card := (feet x.val x.property).1
  have all (x : α) : ∃ i, x ∈ s i := by
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (threefeet x))
    obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    refine ⟨i+1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [List.getD_cons_succ,List.getD_eq_getElem _ _ lt,e]
    exact (mem_filter.mp hv).2
  let P (i : ℕ) (x y : α) := Q.Adj x.val ((u::L).getD i u) ∧ Q.Adj y.val (L.getD i u)
  have hit (i) (hi : i < L.length) (x y : α) (p : P i x y) :
      OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L x.val y.val (L.getD i u) := by
    refine ⟨L.take i,L.drop (i+1),(u::L).getD i u,?_,prefix_head L u i hi,p⟩
    rw [List.getD_eq_getElem _ _ hi,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have sep (i) (hi : i < L.length) (x y : α) (p : P i x y) : x ≠ y :=
    fun e => (hits _ x.property _ y.property _ (hit i hi _ _ p)).1 (congrArg Subtype.val e)
  have unique (i j) (ij : i < j) (hj : j < L.length) (x y : α)
      (p : P i x y) (q : P j x y) : False := by
    have hi := ij.trans hj
    have same := (hits _ x.property _ y.property _ (hit i hi _ _ p)).2 _ (hit j hj _ _ q)
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at same
    exact ij.ne (nd.getElem_inj_iff.mp same)
  have link (i) (_hi : i < L.length) (x y) (a : x ∈ s i) (b : y ∈ s (i+1)) : P i x y := by
    exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  have out (x : V) (hx : x ∈ H) : x ∉ L := (mem_filter.mp hx).2.1
  rw [← len] at longest
  have cap : Fintype.card α = 5 := (Fintype.card_coe H).trans five
  have upper := five_abstract cap L.length s live all P link unique sep
    (local_obstruction u L H out nd chain hlast longest P (fun _ _ _ _ h => h) sep)
  have count : (∑ i ∈ range L.length, (s i).card) =
      ∑ x, (L.toFinset.filter (tag x)).card := tally L u nd hlast tag
  have lower := sum_le_sum (s:=univ) (fun x _ => threefeet x)
  rw [sum_const,card_univ,cap] at lower
  rw [count] at upper
  norm_num at lower
  omega

end RimTurns

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.H2 := by
  intro single shared V _ Q u d packed size _
  let H := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail
  let F := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.feet Q d.support.tail
  by_contra! longest
  have six : 6 ≤ H.card := by
    change 5 ≤ H.card at size
    by_contra! small
    exact RimTurns.five_centres d packed (by change H.card = 5;omega) longest
  have cap := RimTurns.packed_bound d packed longest
  have finish : ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length := by
    by_cases h : (↑H : Set V).PairwiseDisjoint F
    · exact single V Q u d packed six cap h
    apply shared V Q u d packed six cap
    by_contra! missing
    apply h
    intro x hx y hy xy
    apply Finset.disjoint_left.mpr
    intro r h1 h2
    exact missing x hx y hy xy r (List.mem_toFinset.mp (mem_filter.mp h1).1)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  obtain ⟨v,p,ok,long⟩ := finish
  exact long.not_ge (longest v p ok)

end OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1
