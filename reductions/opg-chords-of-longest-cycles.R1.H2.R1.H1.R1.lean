import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1

/-!
Contract each component outside the cycle to one centre. Read the rim in
one direction. If an edge runs from a neighbour of x to a neighbour of y,
the ordered pair (x,y) cannot occur at another edge. Reversing the intervening
segment and using the two centres would yield a longer cycle. A diagonal
pair already allows a single insertion.

Thus with q centres each has between three and q-1 spokes. In particular
q is at least four, and for q = 4 all four stars have exactly three spokes.
The contraction and lifting lemmas are adapted from the companion treatment
of disconnected complements in the fourth reduction.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1

open SimpleGraph
open OMA.S_opg_chords_of_longest_cycles
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1.cycle_incident_edges_le_two from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1
open scoped Classical

variable {V W : Type}

private def QuotientGraph (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y
  symm := by
    constructor
    rintro x y ⟨ne, a, b, e, ha, hb⟩
    exact ⟨ne.symm, b, a, e.symm, hb, ha⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def Fibres (G : SimpleGraph V) (f : V → W) : Prop :=
  ∀ a b, f a = f b → ∃ p : G.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, f z = f a

private lemma liftPath {G : SimpleGraph V} {f : V → W} (hf : Fibres G f)
    {x y : W} (p : (QuotientGraph G f).Walk x y) (hp : p.IsPath)
    (a b : V) (ha : f a = x) (hb : f b = y) :
    ∃ q : G.Walk a b, q.IsPath ∧ p.length ≤ q.length ∧
      ∀ z ∈ q.support, f z ∈ p.support := by
  induction p generalizing a b with
  | nil =>
    obtain ⟨q,hq,hz⟩ := hf a b (ha.trans hb.symm)
    exact ⟨q,hq,Nat.zero_le _,fun z h => by simp [hz z h, ha]⟩
  | @cons x y w e p ih =>
    obtain ⟨s,t,est,hs,ht⟩ := e.2
    obtain ⟨q,hq,hlen,hmem⟩ := ih hp.of_cons t b ht hb
    obtain ⟨r,hr,hrmem⟩ := hf a s (ha.trans hs.symm)
    have hx : x ∉ p.support := (List.nodup_cons.mp hp.support_nodup).1
    have hdis : ∀ z ∈ r.support, z ∉ q.support := by
      intro z hz hz'
      exact hx ((hrmem z hz).trans ha ▸ hmem z hz')
    refine ⟨r.append (.cons est q), ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
        List.nodup_append]
      exact ⟨hr.support_nodup,hq.support_nodup,fun z hz z' hz' eq => hdis z hz (eq.symm ▸ hz')⟩
    · rw [Walk.length_append, Walk.length_cons, Walk.length_cons]
      omega
    · rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_cons]
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_cons.mpr (.inl ((hrmem z h).trans ha))
      · exact List.mem_cons.mpr (.inr (hmem z h))

private lemma liftCycle {G : SimpleGraph V} {f : V → W} (hf : Fibres G f)
    {x : W} (c : (QuotientGraph G f).Walk x x) (hc : c.IsCycle) :
    ∃ a, ∃ d : G.Walk a a, d.IsCycle ∧ c.length ≤ d.length := by
  cases c with
  | nil => exact (hc.not_nil (by simp)).elim
  | cons e p =>
    obtain ⟨a,b,hab,ha,hb⟩ := e.2
    have hp : p.IsPath := by simpa using hc.isPath_tail
    obtain ⟨q,hq,hlen,_⟩ := liftPath hf p hp b a hb ha
    have le : (Walk.cons e p).length ≤ (Walk.cons hab q).length := by
      simpa using hlen
    refine ⟨a,.cons hab q,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨?_, hc.three_le_length.trans le⟩,le⟩
    simpa using hq

private lemma projectReach {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (he : ∀ a b, G.Adj a b → f a ≠ f b → H.Adj (f a) (f b))
    {a b : V} (h : G.Reachable a b) : H.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons x y z e p ih =>
    by_cases hxy : f x = f y
    · rwa [hxy]
    · exact (he x y e hxy).reachable.trans ih

private noncomputable def contract (G : SimpleGraph V) (R : Set V) (v : V) : V :=
  if h : v ∈ R then v else
    (Quot.out ((G.induce Rᶜ).connectedComponentMk ⟨v,h⟩)).val

private lemma fixed (G : SimpleGraph V) {R : Set V} {v : V} (h : v ∈ R) :
    contract G R v = v := dif_pos h

private lemma outside (G : SimpleGraph V) {R : Set V} {v : V} (h : v ∉ R) :
    contract G R v ∉ R := by
  rw [contract, dif_neg h]
  exact (Quot.out ((G.induce Rᶜ).connectedComponentMk ⟨v,h⟩)).property

private lemma unique (G : SimpleGraph V) {R : Set V} {v : V} (h : contract G R v ∈ R) :
    contract G R v = v := fixed G (by by_contra hv; exact outside G hv h)

private lemma same {G : SimpleGraph V} {R : Set V} {a b : V} (ha : a ∉ R) (hb : b ∉ R)
    (h : (G.induce Rᶜ).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
    contract G R a = contract G R b := by
  rw [contract, dif_neg ha, contract, dif_neg hb, ConnectedComponent.sound h]

private lemma fibres (G : SimpleGraph V) (R : Set V) : Fibres G (contract G R) := by
  intro a b hab
  by_cases h : contract G R a ∈ R
  · have e : a = b := (unique G h).symm.trans (hab.trans (unique G (hab ▸ h)))
    subst b
    exact ⟨.nil, .nil, by simp⟩
  have ha : a ∉ R := fun h' => h (by rwa [fixed G h'])
  have hb : b ∉ R := fun h' => h (by rwa [hab, fixed G h'])
  let H := G.induce Rᶜ
  let x : ↥(Rᶜ : Set V) := ⟨a,ha⟩
  let y : ↥(Rᶜ : Set V) := ⟨b,hb⟩
  have hout : Quot.out (H.connectedComponentMk x) = Quot.out (H.connectedComponentMk y) := by
    apply Subtype.ext
    simpa only [contract, dif_neg ha, dif_neg hb] using hab
  have heq : H.connectedComponentMk x = H.connectedComponentMk y := by
    exact (Quot.out_eq (H.connectedComponentMk x)).symm.trans
      ((congrArg H.connectedComponentMk hout).trans (Quot.out_eq (H.connectedComponentMk y)))
  obtain ⟨p,hp⟩ := (ConnectedComponent.exact heq).exists_isPath
  let i : H ↪g G := Embedding.induce Rᶜ
  refine ⟨p.map i.toHom, hp.map i.injective, ?_⟩
  intro z hz
  have hm : z ∈ (p.map i.toHom).support := hz
  rw [Walk.support_map] at hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact (same ha w.property (p.takeUntil w hw).reachable).symm
/-- Only vertices incident to an edge matter. This allows us to retain the
original vertex type and leave the unused representatives isolated. -/
private def RimSystem {Q : SimpleGraph V} {u : V} (d : Q.Walk u u) : Prop :=
  d.IsCycle ∧
  (∀ x y, Q.Adj x y → x ∈ d.support ∨ y ∈ d.support) ∧
  (∀ x ∈ d.support, ∀ y ∈ d.support, Q.Adj x y → s(x,y) ∈ d.edges) ∧
  (∀ x ∈ d.support, ∃ y, y ∉ d.support ∧ Q.Adj x y) ∧
  ∀ S : Finset V, (∀ x ∈ S, x ∈ d.support) → S.card < 3 →
    ∀ a b : ↥((S : Set V)ᶜ : Set V), (∃ x, Q.Adj a.val x) → (∃ y, Q.Adj b.val y) →
      (Q.induce (S : Set V)ᶜ).Reachable a b

private lemma survive [Fintype V] {G : SimpleGraph V} (hG : IsKConnected G 3)
    {R : Set V} (S : Finset V) (hS : ∀ x ∈ S, x ∈ R) (hs : S.card < 3)
    (a b : ↥((S : Set V)ᶜ : Set V))
    (ha : ∃ x, (QuotientGraph G (contract G R)).Adj a.val x)
    (hb : ∃ y, (QuotientGraph G (contract G R)).Adj b.val y) :
    ((QuotientGraph G (contract G R)).induce (S : Set V)ᶜ).Reachable a b := by
  let T : Set V := (S : Set V)ᶜ
  let f : T → T := fun x => ⟨contract G R x.val, by
    intro h
    have e := unique G (hS _ h)
    exact x.property (e ▸ h)⟩
  have pre (z : T) (hz : ∃ w, (QuotientGraph G (contract G R)).Adj z.val w) :
      ∃ t, f t = z := by
    obtain ⟨_,_,t,_,_,e,_⟩ := hz
    have ht : t ∈ T := by
      intro h
      exact z.property (by rw [← e, fixed G (hS t h)]; exact h)
    exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  obtain ⟨x,hx⟩ := pre a ha
  obtain ⟨y,hy⟩ := pre b hb
  rw [← hx, ← hy]
  apply projectReach f _ ((hG.2 S hs).preconnected x y)
  intro v w e ne
  exact ⟨fun he => ne (Subtype.ext he),v.val,w.val,e,rfl,rfl⟩

private lemma keepEdges {G : SimpleGraph V} {u : V} (c : G.Walk u u) :
    ∀ e ∈ c.edges, e ∈ (QuotientGraph G (contract G {x | x ∈ c.support})).edgeSet := by
  intro e
  induction e using Sym2.ind with
  | h x y =>
    intro h
    have he := c.adj_of_mem_edges h
    exact ⟨he.ne,x,y,he,fixed G (c.fst_mem_support_of_mem_edges h),
      fixed G (c.snd_mem_support_of_mem_edges h)⟩

private lemma rim [Fintype V] {G : SimpleGraph V} (hG : IsKConnected G 3)
    (hmin : ∀ x : V, 3 ≤ (G.neighborSet x).ncard)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (hn : ¬ HasChord c) :
    RimSystem (c.transfer _ (keepEdges c)) := by
  let R : Set V := {x | x ∈ c.support}
  let f := contract G R
  have onR {v : V} (hv : f v ∈ c.support) : f v = v :=
    unique G (R := R) hv
  have offR {v : V} (hv : f v ∉ c.support) : v ∉ R :=
    fun h => hv (by change contract G R v ∈ R; rwa [fixed G h])
  refine ⟨hc.transfer _, ?_⟩
  rw [Walk.support_transfer, Walk.edges_transfer]
  refine ⟨?_,?_,?_,fun S hs n a b ha hb => survive hG (R := R) S hs n a b ha hb⟩
  · rintro _ _ ⟨ne,a,b,e,rfl,rfl⟩
    by_contra! h
    exact ne (same (offR h.1) (offR h.2) (Adj.reachable (by exact e)))
  · rintro _ hx _ hy ⟨_,a,b,e,rfl,rfl⟩
    change f a ∈ c.support at hx
    change f b ∈ c.support at hy
    change s(f a, f b) ∈ c.edges
    rw [onR hx,onR hy]
    rw [onR hx] at hx
    rw [onR hy] at hy
    exact of_not_not (fun he => hn ⟨a,b,e,hx,hy,he⟩)
  · intro x hx
    have hx' : x ∈ R := hx
    have ex : ∃ y, G.Adj x y ∧ y ∉ R := by
      by_contra! no
      have sub : (G.neighborSet x).toFinset ⊆
          Finset.univ.filter (fun w => s(x,w) ∈ c.edges) := by
        intro w hw
        have ew : G.Adj x w := by simpa using hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hnw
          exact hn ⟨x,w,ew,hx,no w ew,hnw⟩⟩
      have small := (Finset.card_le_card sub).trans (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1.cycle_incident_edges_le_two hc x)
      rw [← Set.ncard_eq_toFinset_card'] at small
      exact (by omega : ¬ 3 ≤ (G.neighborSet x).ncard) (hmin x)
    obtain ⟨y,e,hy⟩ := ex
    have ht : f y ∉ R := outside G hy
    exact ⟨f y,ht,fun eq => ht (eq ▸ hx'),x,y,e,fixed G hx',rfl⟩

private lemma join {Q : SimpleGraph V} {A B : List V} {a b : V}
    (hA : A.IsChain Q.Adj) (hB : B.IsChain Q.Adj)
    (ha : A.getLast? = some a) (hb : B.head? = some b) (e : Q.Adj a b) :
    (A ++ B).IsChain Q.Adj := by
  apply hA.append hB
  simpa [ha,hb] using e

private lemma closeChain {Q : SimpleGraph V} {x a b : V} {L : List V}
    (hL : L.IsChain Q.Adj) (ha : L.head? = some a) (hb : L.getLast? = some b)
    (ea : Q.Adj x a) (eb : Q.Adj x b) (hn : L.Nodup) (hx : x ∉ L)
    (hl : 2 ≤ L.length) :
    ∃ p : Q.Walk x x, p.IsCycle ∧ p.length = L.length + 1 := by
  have h₁ : (x :: L).IsChain Q.Adj := join (A := [x]) (by simp) hL rfl ha ea
  have h₂ : (x :: L).getLast? = some b := by simp [List.getLast?_cons,hb]
  have h₃ : ((x :: L) ++ [x]).IsChain Q.Adj := join h₁ (by simp) h₂ rfl eb.symm
  have ex : ∃ p : Q.Walk x x, p.support = (x :: L) ++ [x] := by
    let l := (x :: L) ++ [x]
    have ne : l ≠ [] := by simp [l]
    have eq : ∀ a b : V, ∀ p : Q.Walk a b, p.support = l →
        a = x → b = x → ∃ p : Q.Walk x x, p.support = l := by
      rintro a b p he rfl rfl
      exact ⟨p,he⟩
    exact eq _ _ (Walk.ofSupport l ne h₃) (Walk.support_ofSupport _ _) rfl (by simp [l])
  obtain ⟨p,hp⟩ := ex
  have len := p.length_support
  rw [hp] at len
  simp at len
  have e : p.length = L.length+1 := by omega
  refine ⟨p,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩,e⟩
  cases p with
  | nil => simp at e
  | cons _ p =>
    rw [Walk.support_cons, List.cons_append, List.cons.injEq] at hp
    suffices p.IsPath by simpa using this
    apply Walk.IsPath.mk'
    rw [hp.2]
    simpa using (List.perm_append_comm (l₁ := L) (l₂ := [x])).nodup_iff.mpr
      (by simpa using And.intro hx hn)

private def Hit (Q : SimpleGraph V) (u : V) (L : List V) (x y v : V) : Prop :=
  ∃ (A B : List V) (a : V), L = A ++ v :: B ∧
    (u :: A).getLast? = some a ∧ Q.Adj x a ∧ Q.Adj y v

private lemma wrap {Q : SimpleGraph V} {u a v : V} {A D C : List V}
    (h : (u :: (A ++ D ++ v :: C)).IsChain Q.Adj)
    (he : (A ++ D ++ v :: C).getLast? = some u)
    (ha : (u :: A).getLast? = some a) :
    ((v :: C) ++ A).IsChain Q.Adj ∧ ((v :: C) ++ A).getLast? = some a := by
  have endC : (v :: C).getLast? = some u := by
    simpa [List.getLast?_append, List.getLast?_cons] using he
  rw [← List.cons_append, ← List.cons_append] at h
  have first := h.left_of_append.left_of_append
  have last := h.right_of_append
  cases A with
  | nil => simpa using And.intro last (endC.trans (show some u = some a from ha))
  | cons z zs =>
    have edge := (List.isChain_cons_cons.mp first).1
    refine ⟨join last first.of_cons endC rfl edge, ?_⟩
    simpa [List.getLast?_cons, List.getLast?_append] using ha

private def MaxRing (Q : SimpleGraph V) (u : V) (L : List V) : Prop :=
  L.Nodup ∧ (u :: L).IsChain Q.Adj ∧ L.getLast? = some u ∧ 3 ≤ L.length ∧
    ∀ v (p : Q.Walk v v), p.IsCycle → p.length ≤ L.length

private lemma different {Q : SimpleGraph V} {u x v : V} {L : List V}
    (h : MaxRing Q u L) (hx : x ∉ L) (e : Hit Q u L x x v) : False := by
  obtain ⟨A,B,a,rfl,ha,hxa,hxv⟩ := e
  obtain ⟨hn,hc,he,hl,hm⟩ := h
  obtain ⟨hw,hw'⟩ := wrap (D := []) (by simpa using hc) (by simpa using he) ha
    (C := B) (v := v)
  have perm : ((v :: B) ++ A).Perm (A ++ v :: B) := List.perm_append_comm
  obtain ⟨p,hp,eq⟩ := closeChain hw rfl hw' hxv hxa (perm.nodup_iff.mpr hn)
    (fun h => hx (perm.mem_iff.mp h)) (by rw [perm.length_eq]; omega)
  rw [perm.length_eq] at eq
  exact (by omega : ¬ p.length ≤ (A ++ v :: B).length) (hm _ p hp)

private lemma crossing {Q : SimpleGraph V} {u x y v w a b : V} {A B C : List V}
    (h : MaxRing Q u (A ++ (v :: B) ++ w :: C))
    (hx : x ∉ A ++ (v :: B) ++ w :: C) (hy : y ∉ A ++ (v :: B) ++ w :: C)
    (ne : x ≠ y) (ha : (u :: A).getLast? = some a)
    (hb : (u :: (A ++ v :: B)).getLast? = some b)
    (hxa : Q.Adj x a) (hyv : Q.Adj y v) (hxb : Q.Adj x b) (hyw : Q.Adj y w) : False := by
  obtain ⟨hn,hc,he,_,hm⟩ := h
  obtain ⟨hw,hw'⟩ := wrap hc he ha
  rw [← List.cons_append, ← List.cons_append] at hc
  have mid : (v :: B).IsChain Q.Adj := hc.left_of_append.right_of_append
  have last : (v :: B).getLast? = some b := by
    rw [← List.cons_append] at hb
    simpa [List.getLast?_append,List.getLast?_cons] using hb
  let M := (v :: B).reverse
  let N := (w :: C) ++ A
  have m1 : M.head? = some b := by simpa only [M,List.head?_reverse] using last
  have m2 : M.getLast? = some v := by simp [M]
  have mc : M.IsChain Q.Adj := List.isChain_reverse.mpr (mid.imp fun _ _ e => e.symm)
  have nc : (y :: N).IsChain Q.Adj := join (A := [y]) (by simp) hw rfl rfl hyw
  have tc := join mc nc m2 rfl hyv.symm
  have t1 : (M ++ y :: N).head? = some b := by simp [List.head?_append,m1]
  have t2 : (M ++ y :: N).getLast? = some a := by
    change N.getLast? = some a at hw'
    simp [List.getLast?_append,List.getLast?_cons,hw']
  have perm : (M ++ y :: N).Perm (y :: (A ++ (v :: B) ++ w :: C)) := by
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply ((List.reverse_perm _).append_right N).trans
    simpa only [N, List.append_assoc] using
      (List.perm_append_comm (l₁ := (v :: B) ++ w :: C) (l₂ := A))
  obtain ⟨p,hp,eq⟩ := closeChain tc t1 t2 hxb hxa
    (perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hy,hn⟩))
    (fun h => (List.mem_cons.mp (perm.mem_iff.mp h)).elim ne hx)
    (by rw [perm.length_eq]; simp; omega)
  rw [perm.length_eq,List.length_cons] at eq
  have := hm _ p hp
  omega

private lemma uniqueHit {Q : SimpleGraph V} {u x y v w : V} {L : List V}
    (h : MaxRing Q u L) (hx : x ∉ L) (hy : y ∉ L)
    (hv : Hit Q u L x y v) (hw : Hit Q u L x y w) : v = w := by
  have ne : x ≠ y := by rintro rfl; exact different h hx hv
  obtain ⟨A,B,a,hA,ha,hxa,hyv⟩ := hv
  obtain ⟨C,D,b,hC,hb,hxb,hyw⟩ := hw
  rcases List.append_eq_append_iff.mp (hA.symm.trans hC) with ⟨E,ec,eb⟩ | ⟨E,ea,ed⟩
  · cases E with
    | nil => exact (List.cons.inj eb).1
    | cons z Z =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eb
      subst C
      rw [hC] at h hx hy
      exact (crossing h hx hy ne ha hb hxa hyv hxb hyw).elim
  · cases E with
    | nil => exact (List.cons.inj ed).1.symm
    | cons z Z =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj ed
      subst A
      rw [hA] at h hx hy
      exact (crossing h hx hy ne hb ha hxb hyw hxa hyv).elim

open Finset

private noncomputable def hubs [Fintype V] (Q : SimpleGraph V) (L : List V) : Finset V :=
  univ.filter fun x => x ∉ L ∧ ∃ v, Q.Adj x v

private noncomputable def feet (Q : SimpleGraph V) (L : List V) (x : V) : Finset V :=
  L.toFinset.filter (Q.Adj x)

private lemma spokeUpper [Fintype V] {Q : SimpleGraph V} {u : V} {L : List V}
    (h : MaxRing Q u L) (cover : ∀ a ∈ L, ∃ x, x ∉ L ∧ Q.Adj a x)
    {y : V} (hy : y ∈ hubs Q L) :
    (feet Q L y).card + 1 ≤ (hubs Q L).card ∧
    ((feet Q L y).card + 1 = (hubs Q L).card →
      ∀ v ∈ feet Q L y, ∀ x ∈ hubs Q L, ∀ z ∈ hubs Q L,
        Hit Q u L x y v → Hit Q u L z y v → x = z) := by
  have out := (mem_filter.mp hy).2.1
  have hu : u ∈ L := by
    obtain ⟨A,ha⟩ := List.getLast?_eq_some_iff.mp h.2.2.1
    simp [ha]
  have existsLabel (v : V) (hv : v ∈ feet Q L y) :
      ∃ x ∈ (hubs Q L).erase y, Hit Q u L x y v := by
    obtain ⟨hm,hyv⟩ := mem_filter.mp hv
    obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hm)
    let a := (u :: A).getLast (by simp)
    have ha : (u :: A).getLast? = some a := List.getLast?_eq_some_getLast _
    have haL : a ∈ L := by
      have hm' : a ∈ u :: A := List.getLast_mem _
      rcases List.mem_cons.mp hm' with heu | ha'
      · rwa [heu]
      · rw [eq]; simp [ha']
    obtain ⟨x,hx,hax⟩ := cover a haL
    have hit : Hit Q u L x y v := ⟨A,B,a,eq,ha,hax.symm,hyv⟩
    have ne : x ≠ y := by rintro rfl; exact different h hx hit
    exact ⟨x,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,hx,a,hax.symm⟩⟩,hit⟩
  choose! f hf he using existsLabel
  have sub : (feet Q L y).card ≤ ((hubs Q L).erase y).card := by
    apply card_le_card_of_injOn f (fun v hv => hf v hv)
    intro v hv w hw eq
    have hv' := he v hv
    rw [eq] at hv'
    exact uniqueHit h (mem_filter.mp (mem_of_mem_erase (hf w hw))).2.1 out hv' (he w hw)
  refine ⟨(Nat.add_le_add_right sub 1).trans_eq (card_erase_add_one hy), ?_⟩
  intro tight v _hv
  have inj : Set.InjOn f ↑(feet Q L y) := by
    intro i hi j hj eq
    have hit := he i hi
    rw [eq] at hit
    exact uniqueHit h (mem_filter.mp (mem_of_mem_erase (hf j hj))).2.1 out hit (he j hj)
  have full : (feet Q L y).image f = (hubs Q L).erase y := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    rw [card_image_iff.mpr inj]
    have := card_erase_add_one hy
    omega
  have force (x : V) (hx : x ∈ hubs Q L) (hit : Hit Q u L x y v) : x = f v := by
    have hx' := (mem_filter.mp hx).2.1
    have ne : x ≠ y := by rintro rfl; exact different h hx' hit
    have him : x ∈ (feet Q L y).image f := full.symm ▸ mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨w,hw,eq⟩ := mem_image.mp him
    have hw' := he w hw
    rw [eq] at hw'
    rw [uniqueHit h hx' out hit hw']
    exact eq.symm
  exact fun x hx z hz e e' => (force x hx e).trans (force z hz e').symm

private lemma spokeLower [Fintype V] {Q : SimpleGraph V} {u : V} {d : Q.Walk u u}
    (hs : RimSystem d) {L : List V} (hl : ∀ v, v ∈ d.support ↔ v ∈ L)
    (hL : 3 ≤ L.toFinset.card) {x : V} (hx : x ∈ hubs Q L) :
    3 ≤ (feet Q L x).card := by
  obtain ⟨_,hcross,_,cover,stay⟩ := hs
  let S := feet Q L x
  obtain ⟨out,act⟩ := (mem_filter.mp hx).2
  have neigh (z : V) (e : Q.Adj x z) : z ∈ S :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr ((hl z).mp
      ((hcross x z e).resolve_left (fun h => out ((hl x).mp h)))),e⟩
  by_contra! small
  have diff : ¬ L.toFinset ⊆ S :=
    fun incl => (not_lt_of_ge (hL.trans (card_le_card incl))) small
  obtain ⟨a,ha,ha'⟩ := not_subset.mp diff
  have am := List.mem_toFinset.mp ha
  obtain ⟨b,_,hab⟩ := cover a ((hl a).mpr am)
  have xs : x ∉ S := fun h => out (List.mem_toFinset.mp (mem_filter.mp h).1)
  let X : ↥((S : Set V)ᶜ : Set V) := ⟨x,xs⟩
  let A : ↥((S : Set V)ᶜ : Set V) := ⟨a,ha'⟩
  have hr := stay S (fun z hz => (hl z).mpr (List.mem_toFinset.mp (mem_filter.mp hz).1))
    small X A act ⟨b,hab⟩
  have forced (z : ↥((S : Set V)ᶜ : Set V))
      (hz : (Q.induce (S : Set V)ᶜ).Reachable X z) : z.val = x := by
    have hg := ((Q.induce (S : Set V)ᶜ).reachable_iff_reflTransGen X z).mp hz
    clear hz
    induction hg with
    | refl => rfl
    | @tail y z _ e ih =>
      have ey : Q.Adj y.val z.val := e
      rw [ih] at ey
      exact (z.property (neigh _ ey)).elim
  exact out ((show a = x from forced A hr) ▸ am)

private def Packed [Fintype V] {Q : SimpleGraph V} {u : V} (d : Q.Walk u u) : Prop :=
  let L := d.support.tail
  let H := hubs Q L
  RimSystem d ∧
  (∀ x ∈ H, 3 ≤ (feet Q L x).card ∧ (feet Q L x).card < H.card) ∧
  (∀ x ∈ H, ∀ y ∈ H, ∀ v, Hit Q u L x y v → x ≠ y ∧
    ∀ w, Hit Q u L x y w → v = w) ∧
  d.length ≤ ∑ x ∈ H, (feet Q L x).card

private lemma packing [Fintype V] {Q : SimpleGraph V} {u : V} {d : Q.Walk u u}
    (hs : RimSystem d) (longest : ∀ a (p : Q.Walk a a), p.IsCycle → p.length ≤ d.length) :
    Packed d ∧ 4 ≤ (hubs Q d.support.tail).card ∧
    ((hubs Q d.support.tail).card = 4 →
      d.length = 12 ∧ (↑(hubs Q d.support.tail) : Set V).PairwiseDisjoint
        (feet Q d.support.tail)) := by
  let L := d.support.tail
  let H := hubs Q L
  have len : L.length = d.length := by simp [L]
  have last : (u :: L).getLast? = some u := by
    rw [show u :: L = d.support from d.cons_tail_support,
      List.getLast?_eq_some_getLast (by simp), d.getLast_support]
  have three := hs.1.three_le_length
  have hlast : L.getLast? = some u := by
    cases he : L with
    | nil => simp [he] at len; omega
    | cons a A => simpa [he,List.getLast?_cons] using last
  have mem (v : V) : v ∈ d.support ↔ v ∈ L := by
    have hu : u ∈ L := by
      obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hlast
      simp [hA]
    rw [show d.support = u :: L from d.cons_tail_support.symm, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hu) id, Or.inr⟩
  have maxR : MaxRing Q u L := by
    refine ⟨hs.1.support_nodup, ?_, hlast, by omega, ?_⟩
    · rw [show u :: L = d.support from d.cons_tail_support]
      exact d.isChain_adj_support
    · rwa [len]
  have size : L.toFinset.card = d.length :=
    (List.toFinset_card_of_nodup maxR.1).trans len
  have cover (a : V) (ha : a ∈ L) : ∃ x, x ∉ L ∧ Q.Adj a x := by
    obtain ⟨x,hx,e⟩ := hs.2.2.2.1 a ((mem a).mpr ha)
    exact ⟨x,fun h => hx ((mem x).mpr h),e⟩
  have bounds (x : V) (hx : x ∈ H) :
      3 ≤ (feet Q L x).card ∧ (feet Q L x).card < H.card :=
    ⟨spokeLower hs mem (by omega) hx, (spokeUpper maxR cover hx).1⟩
  have sub : L.toFinset ⊆ H.biUnion (feet Q L) := by
    intro v hv
    obtain ⟨x,hx,e⟩ := cover v (List.mem_toFinset.mp hv)
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx,v,e.symm⟩,mem_filter.mpr ⟨hv,e.symm⟩⟩
  have nonempty : H.Nonempty := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.toFinset.card from by omega)
    obtain ⟨x,hx,_⟩ := mem_biUnion.mp (sub hv)
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := nonempty
  refine ⟨⟨hs,bounds,?_,size.ge.trans ((card_le_card sub).trans card_biUnion_le)⟩,
    Nat.succ_le_of_lt (lt_of_le_of_lt (bounds x hx).1 (bounds x hx).2), ?_⟩
  · intro a ha b hb v hv
    have ha' := (mem_filter.mp ha).2.1
    have hb' := (mem_filter.mp hb).2.1
    exact ⟨fun eq => different maxR ha' (eq.symm ▸ hv),
      fun _ hw => uniqueHit maxR ha' hb' hv hw⟩
  intro four
  change H.card = 4 at four
  have exact3 (y : V) (hy : y ∈ H) : (feet Q L y).card = 3 := by
    have := bounds y hy
    omega
  have succ (a : V) (ha : a ∈ L) :
      ∃ (A B : List V) (v : V), L = A ++ v :: B ∧ (u :: A).getLast? = some a := by
    by_cases eq : a = u
    · cases el : L with
      | nil => simp [el] at ha
      | cons v B => exact ⟨[],B,v,rfl,by simp [eq]⟩
    obtain ⟨A,B,e⟩ := List.mem_iff_append.mp ha
    cases B with
    | nil => simp [e, List.getLast?_append,eq] at hlast
    | cons v B =>
      refine ⟨A ++ [a],B,v,by simp [e],?_⟩
      rw [← List.cons_append, List.getLast?_append]
      rfl
  have dis : (↑H : Set V).PairwiseDisjoint (feet Q L) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha',hia⟩ := mem_filter.mp ha
    obtain ⟨A,B,v,eq,he⟩ := succ a (List.mem_toFinset.mp ha')
    have hv : v ∈ L := by rw [eq]; simp
    obtain ⟨y,hy,ev⟩ := cover v hv
    have hyH : y ∈ H := mem_filter.mpr ⟨mem_univ _,hy,v,ev.symm⟩
    exact ne ((spokeUpper maxR cover hyH).2 (by rw [exact3 y hyH]; exact four.symm)
      v (mem_filter.mpr ⟨List.mem_toFinset.mpr hv,ev.symm⟩) i hi j hj
      ⟨A,B,a,eq,he,hia,ev.symm⟩ ⟨A,B,a,eq,he,(mem_filter.mp hb).2,ev.symm⟩)
  have all : H.biUnion (feet Q L) = L.toFinset := by
    exact Subset.antisymm (biUnion_subset.mpr (fun y _ => filter_subset _ _)) sub
  refine ⟨?_,dis⟩
  rw [← size, ← all, card_biUnion dis, sum_congr rfl exact3]
  simp [four]

/-- The four-centre case has twelve rim vertices partitioned into triples. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    Packed d → (hubs Q d.support.tail).card = 4 → d.length = 12 →
    (↑(hubs Q d.support.tail) : Set V).PairwiseDisjoint (feet Q d.support.tail) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

/-- Larger systems retain the ordered-pair restrictions and the quadratic bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    Packed d → 5 ≤ (hubs Q d.support.tail).card →
    d.length ≤ (hubs Q d.support.tail).card * ((hubs Q d.support.tail).card - 1) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R1_H2_R1.H1 := by
  intro h1 h2 V _ G hk hmin u c hc _ _
  by_contra hn
  let R : Set V := {x | x ∈ c.support}
  let Q := QuotientGraph G (contract G R)
  let d := c.transfer Q (keepEdges c)
  have hs : RimSystem d := rim hk hmin c hc.1 hn
  have longest (v : V) (p : Q.Walk v v) (hp : p.IsCycle) : p.length ≤ d.length := by
    obtain ⟨a,q,hq,hle⟩ := liftCycle (fibres G R) p hp
    exact (hle.trans (hc.2 a q hq)).trans_eq (c.length_transfer _).symm
  obtain ⟨hpack,hfour,tight⟩ := packing hs longest
  let H := hubs Q d.support.tail
  have longer : ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length := by
    by_cases h : H.card = 4
    · obtain ⟨eq,dis⟩ := tight h
      exact h1 V Q u d hpack h eq dis
    · change 4 ≤ H.card at hfour
      apply h2 V Q u d hpack (show 5 ≤ H.card from by omega)
      apply hpack.2.2.2.trans
      calc
        _ ≤ ∑ _x ∈ H, (H.card - 1) := sum_le_sum (fun x hx =>
          Nat.le_sub_one_of_lt (hpack.2.1 x hx).2)
        _ = H.card * (H.card - 1) := by simp
  obtain ⟨v,p,hp,gt⟩ := longer
  exact (not_lt_of_ge (longest v p hp)) gt

end OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
