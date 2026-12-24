import FormalConjectures.ErdosProblems.«60»

/-! A one-vertex extension criterion for the Erdős–Simonovits two-copy question.
Credit: @ordinarybob. -/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R3

open SimpleGraph Filter Finset
open scoped Classical

private abbrev C₄ := cycleGraph 4

section Rooted
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (z : V)

private noncomputable def wedges : Finset (V × V × V) := univ.filter fun p =>
  p.1 < p.2.2 ∧ p.2.1 ≠ z ∧ G.Adj z p.1 ∧ G.Adj p.1 p.2.1 ∧
  G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 z

private theorem mem_wedges {p : V × V × V} :
    p ∈ wedges G z ↔ p.1 < p.2.2 ∧ p.2.1 ≠ z ∧ G.Adj z p.1 ∧ G.Adj p.1 p.2.1 ∧
    G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 z := by classical simp [wedges]

private def corners (z a x b : V) : Fin 4 → V := ![z,a,x,b]

private def wedgeCopy (p : V × V × V) (hp : p ∈ wedges G z) : C₄.Copy G := by
  refine ⟨⟨corners z p.1 p.2.1 p.2.2,?_⟩,?_⟩
  · obtain ⟨hlt, hx, h1,h2,h3,h4⟩ := (mem_wedges G z).mp hp
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact h1 | exact h2 | exact h3 | exact h4
      | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
  · obtain ⟨hlt, hx, h1,h2,h3,h4⟩ := (mem_wedges G z).mp hp
    have hza := h1.ne; have hax := h2.ne; have hxb := h3.ne; have hbz := h4.ne
    have hab := hlt.ne
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [corners] at he ⊢ <;> grind

private lemma wedge_val (p : V × V × V) (hp : p ∈ wedges G z) (i : Fin 4) :
    wedgeCopy G z p hp i = corners z p.1 p.2.1 p.2.2 i := rfl

omit [Fintype V] [LinearOrder V] in
private lemma adj_image (c : C₄.Copy G) (u v : V) :
    c.toSubgraph.Adj u v ↔ ∃ i j, C₄.Adj i j ∧ c i = u ∧ c j = v := by
  simp [Copy.toSubgraph, Subgraph.map_adj, Relation.Map]

omit [Fintype V] [LinearOrder V] in
private lemma verts_image (c : C₄.Copy G) (u : V) :
    u ∈ c.toSubgraph.verts ↔ ∃ i, c i = u := by
  simp [Copy.toSubgraph, Subgraph.map_verts]

private lemma sides (p : V × V × V) (hp : p ∈ wedges G z) (y : V) :
    (wedgeCopy G z p hp).toSubgraph.Adj z y ↔ y = p.1 ∨ y = p.2.2 := by
  rw [adj_image]
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    have hi0 : i = 0 := (wedgeCopy G z p hp).injective (hi.trans rfl)
    subst i
    fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact .inl hj.symm
      | exact .inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0,1,by decide,rfl,rfl⟩
    · exact ⟨0,3,by decide,rfl,rfl⟩

private lemma all_corners (p : V × V × V) (hp : p ∈ wedges G z) (y : V) :
    y ∈ (wedgeCopy G z p hp).toSubgraph.verts ↔
      y = z ∨ y = p.1 ∨ y = p.2.1 ∨ y = p.2.2 := by
  rw [verts_image]
  constructor
  · rintro ⟨i,e⟩
    fin_cases i <;> simp [wedge_val,corners] at e <;> grind
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private def rooted := {D : G.Subgraph // Nonempty (D.coe ≃g C₄) ∧ z ∈ D.verts}

private noncomputable def realize (p : {p // p ∈ wedges G z}) : rooted G z :=
  ⟨(wedgeCopy G z p.1 p.2).toSubgraph, ⟨(wedgeCopy G z p.1 p.2).isoToSubgraph.symm⟩,
    (verts_image G _ _).mpr ⟨0,rfl⟩⟩

private lemma realize_injective : Function.Injective (realize G z) := by
  intro ⟨p,hp⟩ ⟨q,hq⟩ h
  have he : (wedgeCopy G z p hp).toSubgraph = (wedgeCopy G z q hq).toSubgraph := congrArg Subtype.val h
  have hs (x : V) : x = p.1 ∨ x = p.2.2 ↔ x = q.1 ∨ x = q.2.2 := by
    rw [← sides G z p hp x, ← sides G z q hq x,he]
  have hlp := ((mem_wedges G z).mp hp).1
  have hlq := ((mem_wedges G z).mp hq).1
  have h1 : p.1 = q.1 := by
    have := (hs p.1).mp (Or.inl rfl)
    have := (hs q.1).mpr (Or.inl rfl)
    grind
  have h3 : p.2.2 = q.2.2 := by
    have := (hs p.2.2).mp (Or.inr rfl)
    grind
  have h2mem := (all_corners G z p hp p.2.1).mpr (Or.inr (Or.inr (.inl rfl)))
  rw [he,all_corners] at h2mem
  obtain ⟨_,hn,hza,hax,hxb,_⟩ := (mem_wedges G z).mp hp
  have hne1 := hax.ne; have hne3 := hxb.ne
  have h2 : p.2.1 = q.2.1 := by grind
  exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

private def rotate (k : Fin 4) : C₄ ≃g C₄ where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    intro i j
    change C₄.Adj (i+k) (j+k) ↔ C₄.Adj i j
    simp [C₄,cycleGraph_adj]

private def reverseC : C₄ ≃g C₄ where
  toEquiv := Equiv.neg _
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

omit [Fintype V] [LinearOrder V] in
private lemma reindex_image (c : C₄.Copy G) (e : C₄ ≃g C₄) :
    (c.comp e.toCopy).toSubgraph = c.toSubgraph := by
  change Subgraph.map (c.toHom.comp e.toHom) ⊤ = _
  rw [Subgraph.map_comp, Subgraph.map_iso_top]

private lemma realize_surjective : Function.Surjective (realize G z) := by
  rintro ⟨D,hiso,hz⟩
  have him : D ∈ Set.range (Copy.toSubgraph (A := C₄) (B := G)) := by
    rw [Copy.range_toSubgraph]; simpa using hiso.map (·.symm)
  obtain ⟨c,rfl⟩ := him
  obtain ⟨i,hi⟩ := (verts_image G c z).mp hz
  let d := c.comp (rotate i).toCopy
  have hd0 : d 0 = z := by change c (0+i) = z; simpa using hi
  have hdimage : d.toSubgraph = c.toSubgraph := reindex_image G c _
  have hd13 : d 1 ≠ d 3 := fun he => (by decide : (1 : Fin 4) ≠ 3) (d.injective he)
  have choice : ∃ e : C₄.Copy G, e 0 = z ∧ e 1 < e 3 ∧ e.toSubgraph = c.toSubgraph := by
    rcases lt_or_gt_of_ne hd13 with h | h
    · exact ⟨d,hd0,h,hdimage⟩
    · refine ⟨d.comp reverseC.toCopy,?_,?_,(reindex_image G d _).trans hdimage⟩
      · change d (-0) = z; simpa using hd0
      · exact h
  obtain ⟨e,he0,h13,he⟩ := choice
  let p : V × V × V := (e 1,e 2,e 3)
  have hp : p ∈ wedges G z := by
    apply (mem_wedges G z).mpr
    rw [← he0]
    exact ⟨h13,fun h => (by decide : (2:Fin 4) ≠ 0) (e.injective h),
      e.toHom.map_rel (by decide : C₄.Adj 0 1),
      e.toHom.map_rel (by decide : C₄.Adj 1 2),
      e.toHom.map_rel (by decide : C₄.Adj 2 3),
      e.toHom.map_rel (by decide : C₄.Adj 3 0)⟩
  refine ⟨⟨p,hp⟩,Subtype.ext ?_⟩
  change (wedgeCopy G z p hp).toSubgraph = c.toSubgraph
  rw [← he]
  apply congrArg Copy.toSubgraph
  ext j
  fin_cases j <;> first | exact he0.symm | rfl

private theorem rooted_count :
    {D : G.Subgraph | Nonempty (D.coe ≃g C₄) ∧ z ∈ D.verts}.ncard = (wedges G z).card := by
  classical
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card {p // p ∈ wedges G z} :=
      Nat.card_congr (Equiv.ofBijective (realize G z) ⟨realize_injective G z,realize_surjective G z⟩).symm
    _ = _ := by simp


omit [Fintype V] [LinearOrder V] in
private theorem free_core_iff :
    C₄.Free (G.deleteIncidenceSet z) ↔
      ∀ D : G.Subgraph, Nonempty (D.coe ≃g C₄) → z ∈ D.verts := by
  constructor
  · intro hf D hD
    by_contra hmiss
    obtain ⟨e⟩ := hD
    let c := D.coeCopy.comp e.symm.toCopy
    have hn (i : Fin 4) : c i ≠ z := by
      have hmem : c i ∈ D.verts := (e.symm i).prop
      exact fun h => hmiss (h ▸ hmem)
    apply hf
    refine ⟨⟨⟨c,?_⟩,c.injective⟩⟩
    intro i j h
    exact deleteIncidenceSet_adj.mpr ⟨c.toHom.map_rel h,hn i,hn j⟩
  · intro hall ⟨c⟩
    let e := (Copy.ofLE _ _ (G.deleteIncidenceSet_le z)).comp c
    have hm := hall e.toSubgraph ⟨e.isoToSubgraph.symm⟩
    obtain ⟨i,hi⟩ := (verts_image G e z).mp hm
    have ha : C₄.Adj i (i+1) := by fin_cases i <;> decide
    have hn := (deleteIncidenceSet_adj.mp (c.toHom.map_rel ha)).2.1
    exact hn hi

/-- Ordered endpoint pairs in a proposed neighborhood together with a common neighbor. -/
private noncomputable def collisions (F : SimpleGraph V) (T : Finset V) : Finset (V × V × V) :=
  univ.filter fun p => p.1 < p.2.2 ∧ p.1 ∈ T ∧ p.2.2 ∈ T ∧ F.Adj p.1 p.2.1 ∧ F.Adj p.2.1 p.2.2

private lemma collisions_delete [DecidableRel G.Adj] :
    collisions (G.deleteIncidenceSet z) (G.neighborFinset z) = wedges G z := by
  classical
  ext p
  simp only [collisions,mem_filter_univ,mem_neighborFinset,deleteIncidenceSet_adj,mem_wedges]
  constructor
  · rintro ⟨ht,ha,hb,⟨hd,_,hx⟩,⟨he,_,_⟩⟩
    exact ⟨ht,hx,ha,hd,he,hb.symm⟩
  · rintro ⟨ht,hx,ha,hd,he,hb⟩
    exact ⟨ht,ha,hb.symm,⟨hd,ha.ne.symm,hx⟩,⟨he,hx,hb.ne⟩⟩

private theorem count_with_free_core [DecidableRel G.Adj] (hf : C₄.Free (G.deleteIncidenceSet z)) :
    {D : G.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard =
      (collisions (G.deleteIncidenceSet z) (G.neighborFinset z)).card := by
  rw [collisions_delete G z,← rooted_count G z]
  congr 1
  ext D
  exact ⟨fun h => ⟨h,(free_core_iff G z).mp hf D h⟩,fun h => h.1⟩

private theorem edges_delete [DecidableRel G.Adj] :
    (G.deleteIncidenceSet z).edgeFinset.card + (G.neighborFinset z).card = G.edgeFinset.card := by
  rw [G.card_edgeFinset_deleteIncidenceSet z, G.card_neighborFinset_eq_degree]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset z)


private def attach (F : SimpleGraph V) (u : V) (T : Finset V) : SimpleGraph V where
  Adj a b := F.Adj a b ∨ (a=u ∧ b∈T ∧ b≠u) ∨ (b=u ∧ a∈T ∧ a≠u)
  symm := ⟨by intro a b h; rcases h with h|h|h; exact .inl h.symm; exact .inr (.inr h); exact .inr (.inl h)⟩
  loopless := ⟨by intro a; rintro (h|⟨ha,_,hn⟩|⟨ha,_,hn⟩); exact F.loopless.irrefl a h; exact hn ha; exact hn ha⟩

omit [Fintype V] [LinearOrder V] in
private lemma attach_core (F : SimpleGraph V) (u : V) (T : Finset V) (hi : ∀ v, ¬F.Adj u v) :
    (attach F u T).deleteIncidenceSet u = F := by
  ext a b
  rw [deleteIncidenceSet_adj]
  change ((F.Adj a b ∨ (a=u ∧ b∈T ∧ b≠u) ∨ (b=u ∧ a∈T ∧ a≠u)) ∧ a≠u ∧ b≠u) ↔ _
  constructor
  · rintro ⟨hf|h|h,ha,hb⟩
    · exact hf
    · exact (ha h.1).elim
    · exact (hb h.1).elim
  · intro h
    exact ⟨.inl h,fun e => hi b (e ▸ h),fun e => hi a (e ▸ h.symm)⟩

private lemma attach_neighbors (F : SimpleGraph V) (u : V) (T : Finset V) (hi : ∀ v, ¬F.Adj u v)
    (hu : u ∉ T) : (attach F u T).neighborFinset u = T := by
  classical
  ext x
  rw [mem_neighborFinset]
  change (F.Adj u x ∨ (u=u ∧ x∈T ∧ x≠u) ∨ (x=u ∧ u∈T ∧ u≠u)) ↔ _
  by_cases hh : x=u
  · subst x; simp [hu]
  · simp [hi,hh]

private theorem attach_card (F : SimpleGraph V) (u : V) (T : Finset V) (hi : ∀ v, ¬F.Adj u v)
    (hu : u ∉ T) : (attach F u T).edgeFinset.card = F.edgeFinset.card + T.card := by
  classical
  have h := edges_delete (attach F u T) u
  have he : ((attach F u T).deleteIncidenceSet u).edgeFinset.card = F.edgeFinset.card := calc
    _ = ((attach F u T).deleteIncidenceSet u).edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = F.edgeSet.ncard := congrArg (fun g : SimpleGraph V => g.edgeSet.ncard) (attach_core F u T hi)
    _ = _ := Set.ncard_eq_toFinset_card' _
  rw [he,attach_neighbors F u T hi hu] at h
  exact h.symm

private theorem attach_count (F : SimpleGraph V) (u : V) (T : Finset V) (hi : ∀ v, ¬F.Adj u v)
    (hu : u ∉ T) (hf : C₄.Free F) :
    {D : (attach F u T).Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = (collisions F T).card := by
  classical
  have h := count_with_free_core (attach F u T) u (by rw [attach_core F u T hi]; exact hf)
  rw [attach_core F u T hi,attach_neighbors F u T hi hu] at h
  exact h

private theorem unique_common (hf : C₄.Free G) {a b x y : V} (hab : a < b)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hay : G.Adj a y) (hyb : G.Adj y b) : x = y := by
  by_contra hn
  apply hf
  have h : (a,y,b) ∈ wedges G x := (mem_wedges G x).mpr ⟨hab,Ne.symm hn,hax.symm,hay,hyb,hxb.symm⟩
  exact ⟨wedgeCopy G x (a,y,b) h⟩

/-- Add the isolated vertex to the center and any set of its independent
neighbors. The new cycles are in bijection with the unordered neighbor pairs. -/
theorem star_extension (F : SimpleGraph V) (s u : V) (A : Finset V)
    (hf : C₄.Free F) (hi : ∀ v, ¬F.Adj s v) (hs : s ≠ u)
    (ha : ∀ a ∈ A, F.Adj u a)
    (hind : ∀ x y, F.Adj u x → F.Adj u y → ¬F.Adj x y) :
    ∃ L : SimpleGraph V, L.edgeFinset.card = F.edgeFinset.card + A.card + 1 ∧
      {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = A.card.choose 2 := by
  classical
  have huA : u ∉ A := fun h => (ha u h).ne rfl
  have hsA : s ∉ A := fun h => hi u (ha s h).symm
  have hT : s ∉ insert u A := by simp [hs,hsA]
  refine ⟨attach F s (insert u A),?_,?_⟩
  · rw [attach_card F s _ hi hT,Finset.card_insert_of_notMem huA]
    omega
  rw [attach_count F s _ hi hT hf,← Finset.card_product_filter_lt]
  let i : V × V ↪ V × V × V := ⟨fun p => (p.1,u,p.2), by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (a,u,b) = (c,u,d) at h
    simpa using h⟩
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have he : collisions F (insert u A) = P.map i := by
    ext p
    obtain ⟨v,x,y⟩ := p
    simp only [collisions, Finset.mem_filter_univ,Finset.mem_insert,Finset.mem_map]
    constructor
    · rintro ⟨hlt,hv,hy,hvx,hxy⟩
      have hvA : v ∈ A := by
        rcases hv with rfl | h
        · rcases hy with rfl | hy
          · exact (hlt.false).elim
          · exact (hind x y hvx (ha y hy) hxy).elim
        · exact h
      have hyA : y ∈ A := by
        rcases hy with rfl | h
        · exact (hind x v hxy.symm (ha v hvA) hvx.symm).elim
        · exact h
      have hx := unique_common F hf hlt hvx hxy (ha v hvA).symm (ha y hyA)
      exact ⟨(v,y),by simpa [P] using And.intro (And.intro hvA hyA) hlt,by subst x; rfl⟩
    · rintro ⟨⟨v',y'⟩,hp,he⟩
      change (v',u,y') = (v,x,y) at he
      cases he
      have hp' : (v ∈ A ∧ y ∈ A) ∧ v < y := by simpa [P] using hp
      exact ⟨hp'.2,Or.inr hp'.1.1,Or.inr hp'.1.2,(ha _ hp'.1.1).symm,ha _ hp'.1.2⟩
  rw [he,Finset.card_map]

end Rooted

private lemma map_free_four {V W : Type*} (F : SimpleGraph V) (i : V ↪ W) (hf : C₄.Free F) :
    C₄.Free (F.map i) := by
  rintro ⟨c⟩
  have hm (k : Fin 4) : ∃ v, i v = c k := by
    have hadj : C₄.Adj k (k+1) := by fin_cases k <;> decide
    obtain ⟨v,_,_,hv,_⟩ := (map_adj i F _ _).mp (c.toHom.map_rel hadj)
    exact ⟨v,hv⟩
  choose p hp using hm
  apply hf
  refine ⟨⟨⟨p,?_⟩,?_⟩⟩
  · intro a b h
    apply map_adj_apply.mp
    rw [hp a,hp b]
    exact c.toHom.map_rel h
  · intro a b h
    apply c.injective
    change c a = c b
    change p a = p b at h
    rw [← hp a,← hp b,h]

/-- Extend an arbitrary finite core at any independent neighborhood. -/
private theorem split_witness {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u : V) (r : ℕ) (hf : C₄.Free G) (hd : r ≤ G.degree u)
    (hind : ∀ x y, G.Adj u x → G.Adj u y → ¬G.Adj x y) :
    ∃ L : SimpleGraph (Fin (Fintype.card V + 1)), L.edgeFinset.card = G.edgeFinset.card + r + 1 ∧
      {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = r.choose 2 := by
  classical
  let i : V ↪ Fin (Fintype.card V + 1) := (Fintype.equivFin V).toEmbedding.trans Fin.castSuccEmb
  let s : Fin (Fintype.card V + 1) := Fin.last _
  have hnone (v : V) : i v ≠ s := by
    change ((Fintype.equivFin V) v).castSucc ≠ Fin.last _
    exact Fin.castSucc_ne_last _
  let F := G.map i
  have hi (v) : ¬F.Adj s v := by
    intro h
    obtain ⟨x,_,_,hx,_⟩ := (map_adj i G _ _).mp h
    exact hnone x hx
  have hN : r ≤ (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree]; exact hd
  obtain ⟨A,hA,hr⟩ := Finset.exists_subset_card_eq hN
  have hA' : ∀ x ∈ A.map i, F.Adj (i u) x := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact map_adj_apply.mpr (by simpa using hA hv)
  have hI (x y : Fin (Fintype.card V+1)) (hx : F.Adj (i u) x) (hy : F.Adj (i u) y) : ¬ F.Adj x y := by
    obtain ⟨u',x',hux,hu,rfl⟩ := (map_adj i G _ _).mp hx
    obtain ⟨u'',y',huy,hu',rfl⟩ := (map_adj i G _ _).mp hy
    have eu := i.injective hu; have eu' := i.injective hu'
    subst u'; subst u''
    exact fun h => hind x' y' hux huy (map_adj_apply.mp h)
  have hff := map_free_four G i hf
  have hw := star_extension F s (i u) (A.map i) hff hi (hnone u).symm hA' hI
  have hem : F.edgeFinset.card = G.edgeFinset.card := by simp [F]
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card] at hem
  simpa only [Finset.card_map,hr,edgeFinset_card,← Nat.card_eq_fintype_card,hem] using hw

/- The projective-plane incidence counts and the C4-free argument below
adapt the checked polarity section of proofs/Erdos60.erdos_60.variants.he_ma_yang.lean
by @fecheteluca. The exact absolute-point count, vertex extension and unique
four-cycle proof are supplied here. The construction is He–Ma–Yang's polarity splitting (arXiv:1912.00986v1,
section 10; see also Howe–Huffman–Kohlmeyer–Kruer, hexagon:2611.00751,
lemma 2.1). -/
/-- The polarity graph of the projective plane over `F`: distinct orthogonal points. -/
private def polG (F : Type*) [Field F] : SimpleGraph (Projectivization F (Fin 3 → F)) where
  Adj x y := x ≠ y ∧ Projectivization.orthogonal x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem polG_adj (F : Type*) [Field F] (x y : Projectivization F (Fin 3 → F)) :
    (polG F).Adj x y ↔ x ≠ y ∧ Projectivization.orthogonal x y := Iff.rfl

private theorem polG_free (F : Type*) [Field F] : (SimpleGraph.cycleGraph 4).Free (polG F) := by
  rintro ⟨f⟩
  have hadj : ∀ a b : Fin 4, (a - b = 1 ∨ b - a = 1) → (polG F).Adj (f a) (f b) :=
    fun a b hab => f.toHom.map_rel (SimpleGraph.cycleGraph_adj.mpr hab)
  have h01 := ((polG_adj F _ _).mp (hadj 0 1 (by decide))).2
  have h21 := ((polG_adj F _ _).mp (hadj 2 1 (by decide))).2
  have h03 := ((polG_adj F _ _).mp (hadj 0 3 (by decide))).2
  have h23 := ((polG_adj F _ _).mp (hadj 2 3 (by decide))).2
  rcases Configuration.ofField.eq_or_eq_of_orthogonal h01 h21 h03 h23 with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)

/-- Absolute points are precisely the points on the line orthogonal to (1,1,1). -/
private lemma absolute_iff (F : Type*) [Field F] [CharP F 2] (hj : (![1,1,1] : Fin 3 → F) ≠ 0)
    (x : Projectivization F (Fin 3 → F)) :
    Projectivization.orthogonal x x ↔ Projectivization.orthogonal x (Projectivization.mk F ![1,1,1] hj) := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.orthogonal_mk hv hv,Projectivization.orthogonal_mk hv hj]
    have e1 : dotProduct v v = (v 0 + v 1 + v 2) * (v 0 + v 1 + v 2) := by
      rw [CharTwo.add_mul_self,CharTwo.add_mul_self]
      simp [dotProduct,Fin.sum_univ_three]
    have e2 : dotProduct v ![1,1,1] = v 0 + v 1 + v 2 := by simp [dotProduct,Fin.sum_univ_three]
    rw [e1,e2,mul_self_eq_zero]

/-- Over characteristic two, a split at r neighbors gains r+1 edges
and produces precisely the binomial coefficient r choose 2 in four-cycles. -/
theorem polarity_witness (F : Type*) [Field F] [Finite F] [CharP F 2]
    (q r : ℕ) (hq : Nat.card F = q) (hr : r ≤ q) :
    ∃ L : SimpleGraph (Fin (q^2+q+2)),
      2 * L.edgeFinset.card = q*(q+1)^2+2*(r+1) ∧
      {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = r.choose 2 := by
  classical
  have : Fintype (Projectivization F (Fin 3 → F)) := Fintype.ofFinite _
  have hcard : Fintype.card (Projectivization F (Fin 3 → F)) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F), hq]
    simp [Finset.sum_range_succ]
    ring
  have hord : Configuration.ProjectivePlane.order (Projectivization F (Fin 3 → F))
      (Projectivization F (Fin 3 → F)) = q := by
    have h1 := Configuration.ProjectivePlane.card_points (Projectivization F (Fin 3 → F))
      (Projectivization F (Fin 3 → F))
    rw [hcard] at h1
    obtain ⟨o, ho⟩ : ∃ o, o = Configuration.ProjectivePlane.order
      (Projectivization F (Fin 3 → F)) (Projectivization F (Fin 3 → F)) := ⟨_, rfl⟩
    rw [← ho] at h1 ⊢
    rcases lt_trichotomy o q with h | h | h
    · exfalso
      nlinarith [Nat.mul_le_mul h.le h.le]
    · exact h
    · exfalso
      nlinarith [Nat.mul_le_mul h.le h.le]
  have hline : ∀ x : Projectivization F (Fin 3 → F),
      (Finset.univ.filter fun y : Projectivization F (Fin 3 → F) =>
        Projectivization.orthogonal y x).card = q + 1 := by
    intro x
    have h1 : Nat.card {p : Projectivization F (Fin 3 → F) // Projectivization.orthogonal p x}
        = Configuration.ProjectivePlane.order (Projectivization F (Fin 3 → F))
          (Projectivization F (Fin 3 → F)) + 1 :=
      Configuration.ProjectivePlane.pointCount_eq (Projectivization F (Fin 3 → F)) x
    rw [hord, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1
  have hN : ∀ x : Projectivization F (Fin 3 → F), (polG F).neighborFinset x =
      (Finset.univ.filter fun y : Projectivization F (Fin 3 → F) =>
        Projectivization.orthogonal y x).erase x := by
    intro x
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter, polG_adj]
    constructor
    · intro h
      exact ⟨h.1.symm, Finset.mem_univ _, Projectivization.orthogonal_comm.mp h.2⟩
    · intro h
      exact ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2.2⟩
  have hdeg : ∀ x : Projectivization F (Fin 3 → F),
      (polG F).degree x + (if Projectivization.orthogonal x x then 1 else 0) = q + 1 := by
    intro x
    have h0 := hline x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN x]
    by_cases hxx : Projectivization.orthogonal x x
    · have h3 := Finset.card_erase_of_mem (show x ∈ (Finset.univ.filter
        fun y : Projectivization F (Fin 3 → F) => Projectivization.orthogonal y x) from by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hxx⟩)
      rw [if_pos hxx]
      omega
    · have h3 := Finset.erase_eq_of_notMem (show x ∉ (Finset.univ.filter
        fun y : Projectivization F (Fin 3 → F) => Projectivization.orthogonal y x) from by
          rw [Finset.mem_filter]
          exact fun h => hxx h.2)
      rw [if_neg hxx, h3]
      omega
  have hj : (![1, 1, 1] : Fin 3 → F) ≠ 0 := by
    intro h
    have h1 := congrFun h 0
    simp at h1
  have habs : (Finset.univ.filter fun x : Projectivization F (Fin 3 → F) =>
      Projectivization.orthogonal x x).card = q + 1 := by
    simp_rw [absolute_iff F hj]
    exact hline _
  have hsum : ∑ x : Projectivization F (Fin 3 → F), (polG F).degree x
      + (Finset.univ.filter fun x : Projectivization F (Fin 3 → F) =>
          Projectivization.orthogonal x x).card = (q ^ 2 + q + 1) * (q + 1) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => hdeg x),
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
  have hedges := SimpleGraph.sum_degrees_eq_twice_card_edges (polG F)
  have hring : (q^2+q+1)*(q+1) = q*(q+1)^2+(q+1) := by ring
  rw [hedges,hring,habs] at hsum
  have hju : (![1,1,0] : Fin 3 → F) ≠ 0 := by
    intro h
    have h' := congrFun h 0
    simp at h'
  let u := Projectivization.mk F (![1,1,0] : Fin 3 → F) hju
  have hau : Projectivization.orthogonal u u := by
    change Projectivization.orthogonal (Projectivization.mk F _ hju) (Projectivization.mk F _ hju)
    rw [Projectivization.orthogonal_mk hju hju]
    simp [dotProduct,Fin.sum_univ_three,CharTwo.add_self_eq_zero]
  have hu := hdeg u
  rw [if_pos hau] at hu
  have hind (x y : Projectivization F (Fin 3 → F)) (hx : (polG F).Adj u x)
      (hy : (polG F).Adj u y) : ¬ (polG F).Adj x y := by
    intro hxy
    have hxu := Projectivization.orthogonal_comm.mp ((polG_adj F _ _).mp hx).2
    have hux := ((polG_adj F _ _).mp hx).1
    have huy := ((polG_adj F _ _).mp hy).1
    exact (Configuration.ofField.eq_or_eq_of_orthogonal hau hxu
      ((polG_adj F _ _).mp hy).2 ((polG_adj F _ _).mp hxy).2).elim hux huy
  have hS := split_witness (polG F) u r (polG_free F) (by omega) hind
  rw [hcard] at hS
  obtain ⟨L,hL,hc⟩ := hS
  exact ⟨L,by omega,hc⟩

theorem powers_of_two_witness (k : ℕ) (hk : 0 < k) :
    ∃ L : SimpleGraph (Fin ((2^k)^2+2^k+2)),
      2 * L.edgeFinset.card = 2^k*(2^k+1)^2+6 ∧
      {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = 1 := by
  have hq : 2 ≤ 2^k := by
    calc 2 = 2^1 := by norm_num
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  simpa using polarity_witness (GaloisField 2 k) (2^k) 2 (GaloisField.card 2 k hk.ne') hq

/-- The excess of the extremal number over the polarity edge count
controls the number of cycles in a graph one edge above the threshold. -/
theorem cycles_one_edge_above (k r : ℕ) (hk : 0 < k) (hr : r ≤ 2^k)
    (hex : 2 * extremalNumber ((2^k)^2+2^k+2) C₄ = 2^k*(2^k+1)^2 + 2*r) :
    ∃ L : SimpleGraph (Fin ((2^k)^2+2^k+2)),
      L.edgeFinset.card = extremalNumber ((2^k)^2+2^k+2) C₄ + 1 ∧
      {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = r.choose 2 := by
  obtain ⟨L,he,hc⟩ := polarity_witness (GaloisField 2 k) (2^k) r (GaloisField.card 2 k hk.ne') hr
  exact ⟨L,by omega,hc⟩

/-- Either endpoint of the unique path can be removed to give a
collision-free neighborhood only one vertex smaller. -/
theorem erase_collision_endpoints {n : ℕ} (F : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (h : (collisions F T).card = 1) :
    ∃ a ∈ T, ∃ b ∈ T, a < b ∧ collisions F (T.erase a) = ∅ ∧
      collisions F (T.erase b) = ∅ := by
  classical
  obtain ⟨⟨a,x,b⟩,hp⟩ := Finset.card_eq_one.mp h
  have hmem : (a,x,b) ∈ collisions F T := by simp [hp]
  have hw := (Finset.mem_filter.mp hmem).2
  refine ⟨a,hw.2.1,b,hw.2.2.1,hw.1,?_,?_⟩
  all_goals
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨v,y,w⟩ hm
    obtain ⟨hlt,hv,hw',hvy,hyw⟩ := (Finset.mem_filter.mp hm).2
    have hmem' : (v,y,w) ∈ collisions F T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt, Finset.mem_of_mem_erase hv, Finset.mem_of_mem_erase hw', hvy, hyw⟩
    rw [hp,Finset.mem_singleton] at hmem'
    cases hmem'
    first | exact (Finset.ne_of_mem_erase hv) rfl | exact (Finset.ne_of_mem_erase hw') rfl

/-- A neighborhood without collisions extends the core to a four-cycle-free
graph. Its edge count therefore gives a certified extremal lower bound. -/
theorem packing_bound {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (s : Fin n) (A : Finset (Fin n)) (hi : ∀ v, ¬F.Adj s v) (hs : s ∉ A)
    (hf : C₄.Free F) (hc : collisions F A = ∅) :
    F.edgeFinset.card + A.card ≤ extremalNumber n C₄ := by
  classical
  let L := attach F s A
  have hfree : C₄.Free L := by
    rintro ⟨c⟩
    have hp : 0 < {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard :=
      (Set.ncard_pos (s := {D : L.Subgraph | Nonempty (D.coe ≃g C₄)})).mpr ⟨c.toSubgraph,⟨c.isoToSubgraph.symm⟩⟩
    have h := attach_count F s A hi hs hf
    rw [hc,Finset.card_empty] at h
    exact (ne_of_gt hp) h
  have hb := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hb
  have he := attach_card F s A hi hs
  change L.edgeFinset.card = _ at he
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card] at hb he ⊢
  omega

/-- In a four-cycle-free core, add the reserved isolated vertex with
neighborhood T. The structural assertion is the extremal bound for sets
with just one two-edge path between their members (each pair ordered once)
when every collision-free replacement neighborhood is strictly smaller. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    C₄.Free F → ∀ (z : Fin n) (T : Finset (Fin n)), (∀ v, ¬ F.Adj z v) → z ∉ T →
    (collisions F T).card = 1 →
    (∀ A : Finset (Fin n), z ∉ A → collisions F A = ∅ → A.card < T.card) →
    F.edgeFinset.card + T.card ≤ extremalNumber n C₄

/-- An extension of a four-cycle-free core has exactly one copy per
two-edge path between distinct members of the new neighborhood. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n),
    C₄.Free (G.deleteIncidenceSet z) →
    {D : G.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard =
      (collisions (G.deleteIncidenceSet z) (G.neighborFinset z)).card

theorem extension_count : H2 := fun _ G _ z hf => count_with_free_core G z hf

theorem main : H1 → H2 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro hbound hcount
  filter_upwards [hbound] with n hbound
  intro G inst excess
  change extremalNumber n C₄ < G.edgeFinset.card at excess
  classical
  by_contra! few
  have contains : C₄ ⊑ G := IsContained.of_extremalNumber_lt_card_edgeFinset (by simpa using excess)
  obtain ⟨c⟩ := contains
  let D := c.toSubgraph
  let z := c 0
  let C : Set G.Subgraph := {A | Nonempty (A.coe ≃g C₄)}
  have hD : D ∈ C := ⟨c.isoToSubgraph.symm⟩
  have hpos : 0 < C.ncard := (Set.ncard_pos (s := C)).mpr ⟨D,hD⟩
  have hsmall : C.ncard ≤ 1 := by change _ < 2 at few; exact Nat.le_of_lt_succ few
  have huniq := Set.ncard_le_one_iff_subsingleton.mp hsmall
  have hz : z ∈ D.verts := (verts_image G c _).mpr ⟨0,rfl⟩
  have hf : C₄.Free (G.deleteIncidenceSet z) := (free_core_iff G z).mpr fun D' hD' =>
    (huniq hD hD') ▸ hz
  have he := hcount n G z hf
  change C.ncard = _ at he
  have hone : (collisions (G.deleteIncidenceSet z) (G.neighborFinset z)).card = 1 := by omega
  have hh := hbound (G.deleteIncidenceSet z) hf z (G.neighborFinset z)
    (fun v h => (deleteIncidenceSet_adj.mp h).2.1 rfl) (by simp) hone (by
      intro A hzA hcA
      have hp := packing_bound (G.deleteIncidenceSet z) z A
        (fun v h => (deleteIncidenceSet_adj.mp h).2.1 rfl) hzA hf hcA
      have he' := edges_delete G z
      omega)
  rw [edges_delete G z] at hh
  exact (not_lt_of_ge hh) excess

/-- The numerical one-vertex condition is also necessary: every
one-collision neighborhood produces an actual graph with just one cycle. -/
theorem criterion_iff : H1 ↔ type_of% @Erdos60.erdos_60.variants.two_copies := by
  constructor
  · exact fun h => main h extension_count
  · intro h
    filter_upwards [h] with n hn
    intro F _ hf s T hi hs hc _
    classical
    by_contra! he
    have hn' := hn (attach F s T) (by rw [attach_card F s T hi hs]; simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using he)
    rw [attach_count F s T hi hs hf,hc] at hn'
    omega

/-- Deleting an edge of the unique cycle gives a four-cycle-free
graph, so a one-cycle example exceeds the extremal number by at most one. -/
theorem single_cycle_edge_bound {n : ℕ} (L : SimpleGraph (Fin n))
    (hc : {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard = 1) :
    L.edgeFinset.card ≤ extremalNumber n C₄ + 1 := by
  classical
  have hh : L.copyCount C₄ = 1 := by
    rw [← hc,copyCount,Set.ncard_eq_toFinset_card']
    congr 1
    ext D
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun h => h.map (·.symm), fun h => h.map (·.symm)⟩
  have hb : C₄ ≠ ⊥ := fun h => by
    have ha : C₄.Adj 0 1 := by decide
    rw [h] at ha
    exact ha
  have hfree := card_edgeFinset_le_extremalNumber (free_killCopies (G:=L) hb)
  have hbnd : L.edgeFinset.card ≤ (L.killCopies C₄).edgeFinset.card + L.copyCount C₄ :=
    le_card_edgeFinset_killCopies_add_copyCount
  rw [Fintype.card_fin] at hfree
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card] at hfree hbnd ⊢
  omega

/-- At each order covered by the construction, the extremal number is
unconditionally at least the polarity edge count plus two. -/
theorem polarity_lower_bound (k : ℕ) (hk : 0 < k) :
    2^k*(2^k+1)^2+4 ≤ 2 * extremalNumber ((2^k)^2+2^k+2) C₄ := by
  obtain ⟨L,he,hc⟩ := powers_of_two_witness k hk
  have hh := single_cycle_edge_bound L hc
  omega

/-- The two-copy assertion would therefore force three extra extremal
edges at every sufficiently large characteristic-two projective order. -/
theorem necessary_polarity_bound (hr : type_of% @Erdos60.erdos_60.variants.two_copies) :
    ∀ᶠ k : ℕ in atTop, 2^k*(2^k+1)^2+6 ≤ 2 * extremalNumber ((2^k)^2+2^k+2) C₄ := by
  have ht : Tendsto (fun k : ℕ => (2^k)^2+2^k+2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    have h : k < 2^k := Nat.lt_two_pow_self
    omega
  filter_upwards [ht.eventually hr, eventually_ge_atTop 1] with k hn hk
  obtain ⟨L,he,hc⟩ := powers_of_two_witness k hk
  have hle : L.edgeFinset.card ≤ extremalNumber ((2^k)^2+2^k+2) C₄ := by
    by_contra! hx
    have htwo := hn L hx
    change 2 ≤ {D : L.Subgraph | Nonempty (D.coe ≃g C₄)}.ncard at htwo
    omega
  omega

/-- Infinitely many upper bounds of the size predicted by He–Ma–Yang
already disprove the two-copy assertion. -/
theorem disproof_of_frequent_upper_bound
    (h : ∃ᶠ k : ℕ in atTop, 2 * extremalNumber ((2^k)^2+2^k+2) C₄ ≤ 2^k*(2^k+1)^2+4) :
    ¬ type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro hr
  apply h
  filter_upwards [necessary_polarity_bound hr] with k hk
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R3
