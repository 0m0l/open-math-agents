import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1

-- Step opg-list-colorings-of-edge-critical-graphs.R1.H1.R1.H1: hypothesis H1 of reduction opg-list-colorings-of-edge-critical-graphs.R1.H1.R1
-- Credit: @para1lel

open Finset OMA.S_opg_list_colorings_of_edge_critical_graphs

/- Work in the conflict graph on edges as in the first reduction by
   @Air-crypto (#168666). Criticality keeps it connected after removing any
   single vertex. This lets us peel the graph while fixing a starting color. -/
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def Conflict (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ e.val = s(u,v) ∧ f.val = s(u,w)

omit [Fintype V] [DecidableEq V] in
private theorem conflict_ne_eta {u v w : V} (hne : v ≠ w) :
    s(u,v) ≠ (s(u,w) : Sym2 V) := by
  intro he
  rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (u,w))).1 he with h | h
  · exact hne (congrArg Prod.snd h)
  · have h₁ : u = w := congrArg Prod.fst h
    have h₂ : v = u := congrArg Prod.snd h
    exact hne (h₂.trans h₁)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem proper_iff {α : Type} {c : Sym2 V → α} :
    IsProperEdgeColoring G c ↔
      ∀ e f : G.edgeSet, Conflict G e f → c e.val ≠ c f.val := by
  constructor
  · intro hc e f h
    obtain ⟨hne, u,v,w,huv,huw,he,hf⟩ := h
    have hneq : v ≠ w := by
      intro hr
      subst w
      exact hne (Subtype.ext (he.trans hf.symm))
    rw [he,hf]
    exact hc u v w huv huw hneq
  · intro hc u v w huv huw hne
    let e : G.edgeSet := ⟨s(u,v), huv⟩
    let f : G.edgeSet := ⟨s(u,w), huw⟩
    have hef : e ≠ f := fun h => conflict_ne_eta hne (congrArg Subtype.val h)
    exact hc e f ⟨hef, u, v, w, huv, huw, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma conflict_symm {x y : G.edgeSet} (h : Conflict G x y) : Conflict G y x := by
  obtain ⟨hne,u,v,w,hv,hw,hx,hy⟩ := h
  exact ⟨hne.symm,u,w,v,hw,hv,hy,hx⟩

omit [DecidableEq V] in
private lemma delete_color (crit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (x : G.edgeSet) : ∃ c : G.edgeSet → Fin G.maxDegree,
    ∀ i j, i ≠ x → j ≠ x → Conflict G i j → c i ≠ c j := by
  obtain ⟨c,hc⟩ := crit _ x.property
  refine ⟨fun i => c i.val, ?_⟩
  rintro i j hi hj ⟨hne,u,v,w,hv,hw,he,hf⟩
  change c i.val ≠ c j.val
  rw [he,hf]
  apply hc u v w
  · exact SimpleGraph.deleteEdges_adj.2 ⟨hv,fun h => hi (Subtype.ext (he.trans h))⟩
  · exact SimpleGraph.deleteEdges_adj.2 ⟨hw,fun h => hj (Subtype.ext (hf.trans h))⟩
  · rintro rfl
    exact hne (Subtype.ext (he.trans hf.symm))

/-- The sides of a cut cannot meet only at a fixed edge b, since the two
colorings could be matched by permuting the colors at b. -/
private lemma crossing (bad : ¬ EdgeColorable G G.maxDegree)
    (crit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (S : Finset G.edgeSet) (hs : S.Nonempty) (b z : G.edgeSet)
    (hb : b ∉ S) (hz : z ∉ S) (hzb : z ≠ b) :
    ∃ x ∈ S, ∃ w ∉ S, w ≠ b ∧ Conflict G x w := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := hs
  obtain ⟨d,hd⟩ := delete_color G crit a
  obtain ⟨f,hf⟩ := delete_color G crit z
  let p := Equiv.swap (f b) (d b)
  let c (i : G.edgeSet) := if i ∈ S then p (f i) else d i
  have inside (i : G.edgeSet) (hi : i ∈ S ∨ i = b) : c i = p (f i) ∧ i ≠ z := by
    rcases hi with hi|rfl
    · exact ⟨if_pos hi,fun e => hz (e ▸ hi)⟩
    · exact ⟨by simp [c,hb,p],hzb.symm⟩
  have onLeft (i j : G.edgeSet) (hi : i ∈ S) (hij : Conflict G i j) : c i ≠ c j := by
    obtain ⟨ei,ni⟩ := inside i (Or.inl hi)
    have hj : j ∈ S ∨ j = b := by
      by_contra! hw
      exact h i hi j hw.1 hw.2 hij
    obtain ⟨ej,nj⟩ := inside j hj
    rw [ei,ej]
    exact p.injective.ne (hf _ _ ni nj hij)
  let C (e : Sym2 V) := if h : e ∈ G.edgeSet then c ⟨e,h⟩ else c b
  apply bad
  refine ⟨C,(proper_iff G).2 ?_⟩
  intro i j hij
  have hiC (w : G.edgeSet) : C w.val = c w := by simp [C,w.property]
  rw [hiC, hiC]
  by_cases hi : i ∈ S
  · exact onLeft i j hi hij
  by_cases hj : j ∈ S
  · exact (onLeft j i hj (conflict_symm G hij)).symm
  simp only [c,if_neg hi,if_neg hj]
  exact hd _ _ (fun e => hi (e.symm ▸ ha)) (fun e => hj (e.symm ▸ ha)) hij

private lemma endpoint_unique (hdeg : G.maxDegree ≤ 2) {u v s t : V}
    (hv : G.Adj u v) (hs : G.Adj u s) (ht : G.Adj u t) (sn : s ≠ v) (tn : t ≠ v) : s = t := by
  have h : ((G.neighborFinset u).erase v).card ≤ 1 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hv),G.card_neighborFinset_eq_degree]
    have hh := G.degree_le_maxDegree u
    omega
  exact card_le_one_iff.mp h (mem_erase.mpr ⟨sn,(G.mem_neighborFinset _ _).mpr hs⟩)
    (mem_erase.mpr ⟨tn,(G.mem_neighborFinset _ _).mpr ht⟩)

private lemma other_endpoint (hdeg : G.maxDegree ≤ 2) {x w y : G.edgeSet} {u v t : V}
    (hx : x.val = s(u,v)) (hw : w.val = s(u,t)) (hv : G.Adj u v) (ht : G.Adj u t)
    (xw : x ≠ w) (hy : Conflict G x y) (ny : y ≠ w) :
    ∃ r, G.Adj v r ∧ r ≠ u ∧ y.val = s(v,r) := by
  obtain ⟨hne,i,j,r,hj,hr,hx',hy'⟩ := hy
  rcases Sym2.eq_iff.mp (hx'.symm.trans hx) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e : r = t := by
      apply endpoint_unique G hdeg hv hr ht
      · rintro rfl; exact hne (Subtype.ext (hx.trans hy'.symm))
      · rintro rfl; exact xw (Subtype.ext (hx.trans hw.symm))
    subst t
    exact (ny (Subtype.ext (hy'.trans hw.symm))).elim
  · refine ⟨r,hr,?_,hy'⟩
    rintro rfl
    exact hne (Subtype.ext (hx'.trans hy'.symm))

private lemma one_other (hdeg : G.maxDegree ≤ 2) {x w : G.edgeSet} (hxw : Conflict G x w)
    {y z : G.edgeSet} (hy : Conflict G x y) (hz : Conflict G x z)
    (ny : y ≠ w) (nz : z ≠ w) : y = z := by
  obtain ⟨n,u,v,t,hv,ht,hx,hw⟩ := hxw
  obtain ⟨r,hr,nr,ey⟩ := other_endpoint G hdeg hx hw hv ht n hy ny
  obtain ⟨s,hs,ns,ez⟩ := other_endpoint G hdeg hx hw hv ht n hz nz
  have eq := endpoint_unique G hdeg hv.symm hr hs nr ns
  subst s
  exact Subtype.ext (ey.trans ez.symm)

private lemma color_with_anchor (hdeg : G.maxDegree ≤ 2) (bad : ¬ EdgeColorable G G.maxDegree)
    (crit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (L : G.edgeSet → Finset ℕ) (hsize : ∀ x, 1 < (L x).card)
    {e f : G.edgeSet} (hef : Conflict G f e) {a : ℕ} (ha : a ∈ L e) (hf : a ∉ L f)
    (S : Finset G.edgeSet) (he : e ∈ S) :
    ∃ c : G.edgeSet → ℕ, c e = a ∧ (∀ i ∈ S, c i ∈ L i) ∧
      ∀ i ∈ S, ∀ j ∈ S, Conflict G i j → c i ≠ c j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases h : (S.erase e).Nonempty
  case neg =>
    have only (i) (hi : i ∈ S) : i = e := by
      by_contra hn
      exact h ⟨i,mem_erase.mpr ⟨hn,hi⟩⟩
    refine ⟨fun _ => a,rfl,fun i hi => ?_,fun i hi j hj hij => ?_⟩
    · rwa [only i hi]
    · exact (hij.1 ((only i hi).trans (only j hj).symm)).elim
  -- Peel f first. In subsequent subsets, criticality supplies a neighbor
  -- outside the subset, leaving only one possible conflict on reinsertion.
  have step : ∃ x ∈ S.erase e, ∃ w, Conflict G x w ∧ (w ∈ S → w = e ∧ x = f) := by
    by_cases hs : f ∈ S
    · exact ⟨f,mem_erase.mpr ⟨hef.1,hs⟩,e,hef,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨x,hx,w,hw,ne,hc⟩ := crossing G bad crit (S.erase e) h e f
      (notMem_erase _ _) (fun k => hs (mem_erase.mp k).2) hef.1
    exact ⟨x,hx,w,hc,fun k => (hw (mem_erase.mpr ⟨ne,k⟩)).elim⟩
  obtain ⟨x,hx,w,hxw,hw⟩ := step
  obtain ⟨nxe,hxs⟩ := mem_erase.mp hx
  obtain ⟨c,hc,hL,hP⟩ := ih (S.erase x) (erase_ssubset hxs) (mem_erase.mpr ⟨nxe.symm,he⟩)
  let F := S.filter fun i => Conflict G x i ∧ i ≠ w
  have hF : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,ri,ni⟩ := mem_filter.mp hi
    obtain ⟨_,rj,nj⟩ := mem_filter.mp hj
    exact one_other G hdeg hxw ri rj ni nj
  obtain ⟨b,hb,hfree⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (f := c) (s := F) |>.trans hF) (hsize x))
  have avail (i) (hi : i ∈ S) (hxi : Conflict G x i) : b ≠ c i := by
    intro eq
    by_cases ni : i = w
    · subst i
      obtain ⟨ew,ex⟩ := hw hi
      rw [eq,ew,hc,ex] at hb
      exact hf hb
    · exact hfree (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hxi,ni⟩,eq.symm⟩)
  refine ⟨fun i => if i = x then b else c i,by simp [nxe.symm,hc],?_,?_⟩
  · intro i hi
    dsimp only
    split
    · rename_i eq; rwa [eq]
    · rename_i ni; exact hL i (mem_erase.mpr ⟨ni,hi⟩)
  · intro i hi j hj hij
    by_cases ni : i = x
    · subst i; simpa [hij.1.symm] using avail j hj hij
    by_cases nj : j = x
    · subst j; simpa [ni] using (avail i hi (conflict_symm G hij)).symm
    simp only [if_neg ni,if_neg nj]
    exact hP i (mem_erase.mpr ⟨ni,hi⟩) j (mem_erase.mpr ⟨nj,hj⟩) hij

end

theorem OMA.solution : OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ hdeg bad crit L hsize _ hpal hocc
  let P := univ.biUnion fun e : G.edgeSet => L e.val
  have hP : P.card = G.maxDegree + 1 := hpal
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
  obtain ⟨a,ha,hmiss⟩ := exists_mem_notMem_of_card_lt_card
    (show (L i.val).card < P.card by rw [hsize _ i.property,hP];omega)
  obtain ⟨u,v,w,hv,hw,hne,hab,haz⟩ := hocc a ha
  have hl : 1 < G.maxDegree := by
    apply lt_of_lt_of_le _ (G.degree_le_maxDegree u)
    rw [← G.card_neighborFinset_eq_degree, one_lt_card]
    exact ⟨v,(G.mem_neighborFinset _ _).mpr hv,w,(G.mem_neighborFinset _ _).mpr hw,hne⟩
  let b : G.edgeSet := ⟨s(u,v),hv⟩
  let z : G.edgeSet := ⟨s(u,w),hw⟩
  let S := univ.filter fun j : G.edgeSet => a ∉ L j.val
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hmiss⟩⟩
  have hb : b ∉ S := fun h => (mem_filter.mp h).2 hab
  have hz : z ∉ S := fun h => (mem_filter.mp h).2 haz
  have hzb : z ≠ b := fun h => conflict_ne_eta hne (congrArg Subtype.val h.symm)
  obtain ⟨f,hf,e,he,_,hfe⟩ := crossing G bad crit S hS b z hb hz hzb
  have hae : a ∈ L e.val := by
    by_contra hn
    exact he (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have hL (x : G.edgeSet) : 1 < (L x.val).card := by rwa [hsize _ x.property]
  obtain ⟨c,_,hc,hcol⟩ := color_with_anchor G hdeg bad crit (fun x => L x.val) hL
    hfe hae (mem_filter.mp hf).2 univ (mem_univ _)
  let C (i : Sym2 V) := if h : i ∈ G.edgeSet then c ⟨i,h⟩ else 0
  refine ⟨C,(proper_iff G).2 ?_,?_⟩
  · intro i j hij
    simpa [C,i.property,j.property] using hcol i (mem_univ _) j (mem_univ _) hij
  · intro i hi
    simpa [C,hi] using hc ⟨i,hi⟩ (mem_univ _)
