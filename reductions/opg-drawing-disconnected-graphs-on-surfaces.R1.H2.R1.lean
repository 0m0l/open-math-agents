import OMAReductions.R_opg_drawing_disconnected_graphs_on_surfaces_R1

namespace OMA.R_opg_drawing_disconnected_graphs_on_surfaces_R1_H2_R1

open OMA.S_opg_drawing_disconnected_graphs_on_surfaces

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Surface}

/-- A vertex in a side image belongs to that side, even if witnessed by an arc. -/
private lemma vertexSide (D : Drawing G S.space) (p : Fin n → Bool)
    (hp : ∀ u v, G.Adj u v → p u = p v) (v : Fin n) (b : Bool)
    (h : D.vertex v ∈ D.partImage p b) : p v = b := by
  rcases h with ⟨w,hw,eq⟩ | ⟨e,he,t,ht⟩
  · rw [← D.vertex.injective eq]
    exact hw
  · rcases D.vertex_on_arc v e t ht.symm with rfl | rfl
    · exact he
    · exact (hp _ _ e.property.2).symm.trans he

private lemma mixed (D : Drawing G S.space) (p : Fin n → Bool)
    (hp : ∀ u v, G.Adj u v → p u = p v) (x : S.space)
    (h : x ∈ D.partImage p false ∩ D.partImage p true) :
    ∃ e f : Edge G, p e.val.1 = false ∧ p f.val.1 = true ∧
      x ∈ D.edgeImage e ∧ x ∈ D.edgeImage f := by
  have hn : x ∉ Set.range D.vertex := by
    rintro ⟨v,rfl⟩
    exact Bool.false_ne_true ((vertexSide D p hp v false h.1).symm.trans
      (vertexSide D p hp v true h.2))
  rcases h with ⟨⟨v,_,hv⟩ | ⟨e,he,hx⟩, ⟨w,_,hw⟩ | ⟨f,hf,hy⟩⟩
  · exact (hn ⟨v,hv⟩).elim
  · exact (hn ⟨v,hv⟩).elim
  · exact (hn ⟨w,hw⟩).elim
  · exact ⟨e,f,he,hf,hx,hy⟩

private lemma constantOnWalk (p : Fin n → Bool) (hp : ∀ u v, G.Adj u v → p u = p v)
    {u v : Fin n} (w : G.Walk u v) : p u = p v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hp _ _ h).trans ih

/-- Redraw when some union of components meets its complement in just one point. -/
def H1 : Prop :=
  ∀ (T : Surface) (m : ℕ) (K : SimpleGraph (Fin m)) (D : Drawing K T.space),
    D.IsProper → ∀ p : Fin m → Bool, (∀ u v, K.Adj u v → p u = p v) →
    ∀ x : T.space, D.partImage p false ∩ D.partImage p true = {x} →
    ∃ D' : Drawing K T.space, D'.IsProper ∧ D'.crossings.ncard < D.crossings.ncard

/-- Redraw in the presence of a cycle of contacts between graph components.
The return route may follow graph edges and switch arcs at points other than x. -/
def H2 : Prop :=
  ∀ (T : Surface) (m : ℕ) (K : SimpleGraph (Fin m)) (D : Drawing K T.space),
    D.IsProper → ∀ (x : T.space) (e f : Edge K),
    x ∈ D.edgeImage e → x ∈ D.edgeImage f → ¬ K.Reachable e.val.1 f.val.1 →
    Relation.ReflTransGen (fun u v => K.Adj u v ∨
      ∃ (a b : Edge K) (y : T.space), a.val.1 = u ∧ b.val.1 = v ∧
        y ≠ x ∧ y ∈ D.edgeImage a ∧ y ∈ D.edgeImage b) e.val.1 f.val.1 →
    ∃ D' : Drawing K T.space, D'.IsProper ∧ D'.crossings.ncard < D.crossings.ncard

theorem main : H1 → H2 → OMA.R_opg_drawing_disconnected_graphs_on_surfaces_R1.H2 := by
  classical
  intro bridge cycle T m K p hp _ D hd hmin
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,f,he,hf,xe,xf⟩ := mixed D p hp x ⟨hx,hy⟩
  have sep : ¬ K.Reachable e.val.1 f.val.1 := by
    rintro ⟨w⟩
    exact Bool.false_ne_true (he.symm.trans ((constantOnWalk p hp w).trans hf))
  let R : Fin m → Fin m → Prop := fun u v => K.Adj u v ∨
    ∃ (a b : Edge K) (y : T.space), a.val.1 = u ∧ b.val.1 = v ∧
      y ≠ x ∧ y ∈ D.edgeImage a ∧ y ∈ D.edgeImage b
  let A := Relation.ReflTransGen R e.val.1
  by_cases h : A f.val.1
  · obtain ⟨D',hd',lt⟩ := cycle T m K D hd x e f xe xf sep h
    exact lt.not_ge (hmin D' hd')
  let q : Fin m → Bool := fun u => if A u then false else true
  have same (u v : Fin m) (r : R u v) (s : R v u) : q u = q v := by
    have eq : A u ↔ A v := ⟨fun t => t.tail r, fun t => t.tail s⟩
    simp only [q, eq]
  have hq (u v : Fin m) (a : K.Adj u v) : q u = q v :=
    same u v (.inl a) (.inl a.symm)
  have cut : D.partImage q false ∩ D.partImage q true = {x} := by
    ext y
    constructor
    · intro hy'
      obtain ⟨a,b,ha,hb,ya,yb⟩ := mixed D q hq y hy'
      change y = x
      by_contra ne
      have eq := same a.val.1 b.val.1 (.inr ⟨a,b,y,rfl,rfl,ne,ya,yb⟩)
        (.inr ⟨b,a,y,rfl,rfl,ne,yb,ya⟩)
      exact Bool.false_ne_true (ha.symm.trans (eq.trans hb))
    · rintro (rfl : y = x)
      have start : A e.val.1 := Relation.ReflTransGen.refl
      exact ⟨.inr ⟨e,if_pos start,xe⟩,.inr ⟨f,if_neg h,xf⟩⟩
  obtain ⟨D',hd',lt⟩ := bridge T m K D hd q hq x cut
  exact lt.not_ge (hmin D' hd')

end OMA.R_opg_drawing_disconnected_graphs_on_surfaces_R1_H2_R1
