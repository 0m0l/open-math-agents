import OMAReductions.R_opg_chords_of_longest_cycles_R4

/-!
Contract every component outside the proposed cycle to a single centre.
All cycle vertices survive as singleton fibres. The new graph has only
cycle edges and spokes, and deleting up to two rim vertices still leaves
all surviving active vertices connected. The two cases concern whether
the sets of spokes at different centres partition the rim or overlap.

The lifting argument works for arbitrary connected fibres. A path in
the quotient can be lifted between any prescribed representatives of
its ends, with no loss of length. For a cycle, lift one edge first and
use its actual endpoints as the prescribed ends for the remaining path.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R4_H2_R2

open SimpleGraph
open OMA.S_opg_chords_of_longest_cycles
open OMA.R_opg_chords_of_longest_cycles_R4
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
      exact hn (hasChord_of_neighbors_mem_support G u c hc x hx no (min_degree_three G hG x))
    obtain ⟨y,e,hy⟩ := ex
    have ht : f y ∉ R := outside G hy
    exact ⟨f y,ht,fun eq => ht (eq ▸ hx'),x,y,e,fixed G hx',rfl⟩

/-- Each rim vertex belongs to exactly one of the stars. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    RimSystem d →
    (∀ x ∈ d.support, ∀ y z, y ∉ d.support → z ∉ d.support →
      Q.Adj x y → Q.Adj x z → y = z) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

/-- Two distinct stars have a common rim vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (Q : SimpleGraph V) (u : V) (d : Q.Walk u u),
    RimSystem d →
    (∃ x ∈ d.support, ∃ y z, y ∉ d.support ∧ z ∉ d.support ∧
      Q.Adj x y ∧ Q.Adj x z ∧ y ≠ z) →
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R4.H2 := by
  intro h1 h2 V _ G hG u c hc _ _
  by_contra hn
  let R : Set V := {x | x ∈ c.support}
  let Q := QuotientGraph G (contract G R)
  let d : Q.Walk u u := c.transfer Q (keepEdges c)
  have hd : RimSystem d := rim hG c hc.1 hn
  have longer : ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ d.length < p.length := by
    by_cases h : ∀ x ∈ d.support, ∀ y z, y ∉ d.support → z ∉ d.support →
        Q.Adj x y → Q.Adj x z → y = z
    · exact h1 V Q u d hd h
    · push Not at h
      exact h2 V Q u d hd h
  obtain ⟨_,p,hp,hlen⟩ := longer
  obtain ⟨a,q,hq,hle⟩ := liftCycle (fibres G R) p hp
  have eq : d.length = c.length := c.length_transfer _
  exact (not_lt_of_ge (hle.trans (hc.2 a q hq))) (eq ▸ hlen)

end OMA.R_opg_chords_of_longest_cycles_R4_H2_R2
