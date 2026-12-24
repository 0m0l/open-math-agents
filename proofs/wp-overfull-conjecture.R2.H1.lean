import OMAReductions.R_wp_overfull_conjecture_R2

/-!
# The overfull criterion at maximum degree two

Credit: @Cameron-Lyons
The order bound leaves at most five vertices. Five edges force the
whole graph to be overfull. Otherwise the line graph has at most four
vertices, so a failure of two-colourability forces a triangle. The
degree bound rules out three edges through one vertex, hence this
triangle comes from an overfull triangle in the original graph.
-/

namespace SmallOverfull

open Finset SimpleGraph OMA.S_wp_overfull_conjecture

variable {V : Type} [Fintype V]

theorem greedy (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 0 < k)
    (small : ∀ v, (univ.filter (H.Adj v)).card < k) : H.Colorable k := by
  classical
  have aux (S : Finset V) : ∃ c : V → Fin k,
      ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      have size : ((univ.filter (H.Adj a)).image c).card < (univ : Finset (Fin k)).card := by
        simpa only [card_univ, Fintype.card_fin] using (card_image_le.trans_lt (small a))
      obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card size
      have avoid (x : V) (h : H.Adj a x) : t ≠ c x := fun he =>
        ht (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, he.symm⟩)
      refine ⟨fun x => if x = a then t else c x, ?_⟩
      intro x hx y hy h
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact (h.ne rfl).elim
      · simpa [h.ne.symm] using avoid _ h
      · simpa [h.ne] using (avoid _ h.symm).symm
      · have xne : x ≠ a := by rintro rfl; contradiction
        have yne : y ≠ a := by rintro rfl; contradiction
        simpa [xne, yne] using hc x hx y hy h
  obtain ⟨c,hc⟩ := aux univ
  exact ⟨Coloring.mk c fun {x y} h => hc x (mem_univ x) y (mem_univ y) h⟩

lemma triangle (H : SimpleGraph V) [DecidableRel H.Adj] (hv : Fintype.card V ≤ 4)
    (bad : ¬ H.Colorable 2) : ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x := by
  classical
  by_contra none
  have high : ∃ v, 2 ≤ (univ.filter (H.Adj v)).card := by
    by_contra! low
    exact bad (greedy H (by decide) low)
  obtain ⟨v, deg⟩ := high
  apply bad
  refine ⟨Coloring.mk (fun a => if H.Adj v a then (1 : Fin 2) else 0) ?_⟩
  intro a b hab
  by_cases h : H.Adj v a
  · have g : ¬ H.Adj v b := fun g => none ⟨v,a,b,h,hab,g.symm⟩
    simp [h,g]
  by_cases g : H.Adj v b
  · simp [h,g]
  exfalso
  have va : v ≠ a := by rintro rfl; exact g hab
  have vb : v ≠ b := by rintro rfl; exact h hab.symm
  let t : Finset V := {v,a,b}
  have size : t.card = 3 := by simp [t, va, vb, hab.ne]
  have dis : Disjoint t (univ.filter (H.Adj v)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have adj := (mem_filter.mp hw').2
    simp only [t, mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact adj.ne rfl
    · exact h adj
    · exact g adj
  have bound := card_le_univ (t ∪ univ.filter (H.Adj v))
  rw [card_union_of_disjoint dis, size] at bound
  omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma one_other (hg : G.maxDegree = 2) {v : V} {e f g : G.edgeSet}
    (he : v ∈ e.val) (hf : v ∈ f.val) (hh : v ∈ g.val) (h1 : e ≠ f) (h2 : e ≠ g) :
    f = g := by
  classical
  by_contra h3
  have size : ({e.val,f.val,g.val} : Finset (Sym2 V)).card = 3 := by
    have ef : e.val ≠ f.val := fun a => h1 (Subtype.ext a)
    have eg : e.val ≠ g.val := fun a => h2 (Subtype.ext a)
    have fg : f.val ≠ g.val := fun a => h3 (Subtype.ext a)
    simp [ef,eg,fg]
  have sub : ({e.val,f.val,g.val} : Finset (Sym2 V)) ⊆ G.incidenceFinset v := by
    intro w hw
    rw [mem_incidenceFinset]
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨e.property, he⟩
    · exact ⟨f.property, hf⟩
    · exact ⟨g.property, hh⟩
  have le := card_le_card sub
  rw [size, card_incidenceFinset_eq_degree] at le
  exact (by omega : ¬3 ≤ G.maxDegree) (le.trans (G.degree_le_maxDegree v))

lemma three_colors (hg : G.maxDegree = 2) : G.lineGraph.Colorable 3 := by
  classical
  apply greedy G.lineGraph (by decide)
  intro e
  obtain ⟨⟨a,b⟩,he⟩ := Sym2.mk_surjective e.val
  change s(a,b) = e.val at he
  let A (v : V) : Finset G.edgeSet := univ.filter fun f => e ≠ f ∧ v ∈ f.val
  have atMost (v : V) (hv : v ∈ e.val) : (A v).card ≤ 1 := by
    rw [card_le_one]
    intro f hf g hgg
    obtain ⟨_,ne₁,mem₁⟩ := mem_filter.mp hf
    obtain ⟨_,ne₂,mem₂⟩ := mem_filter.mp hgg
    exact one_other hg hv mem₁ mem₂ ne₁ ne₂
  have sub : univ.filter (G.lineGraph.Adj e) ⊆ A a ∪ A b := by
    intro f hf
    obtain ⟨ne, v, ev, fv⟩ := lineGraph_adj_iff_exists.mp (mem_filter.mp hf).2
    rw [← he, Sym2.mem_iff] at ev
    rcases ev with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ne,fv⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ne,fv⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have ha := atMost a (by rw [← he]; simp)
  have hb := atMost b (by rw [← he]; simp)
  omega

lemma twice_count {U : Type} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard ≤ Fintype.card U * H.maxDegree := by
  classical
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  exact (sum_le_sum (s := univ) (fun v _ => H.degree_le_maxDegree v)).trans (by simp)

lemma filled (hg : G.maxDegree = 2) (S : G.Subgraph)
    (hn : S.verts.ncard = 3 ∨ S.verts.ncard = 5) (he : S.verts.ncard ≤ S.edgeSet.ncard) :
    IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  classical
  have top : S.coe.maxDegree ≤ G.maxDegree := by
    apply S.coe.maxDegree_le_of_forall_degree_le
    intro v
    rw [S.coe_degree]
    exact (S.degree_le _).trans (G.degree_le_maxDegree _)
  have proj : S.edgeSet.ncard ≤ S.coe.edgeSet.ncard := by
    rw [← S.image_coe_edgeSet_coe]
    exact Set.ncard_image_le
  have count := twice_count S.coe
  have vs : Fintype.card S.verts = S.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [vs] at count
  have h2 : subMaxDegree S = 2 := by
    change S.coe.maxDegree = 2
    rcases hn with h | h <;> rw [h] at count <;> omega
  exact ⟨by unfold IsOverfull; rw [h2]; omega, h2.trans hg.symm⟩

lemma triangle_overfull (hg : G.maxDegree = 2) {e f g : G.edgeSet}
    (ef : G.lineGraph.Adj e f) (fg : G.lineGraph.Adj f g) (ge : G.lineGraph.Adj g e) :
    ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  classical
  obtain ⟨h₁,x,ex,fx⟩ := lineGraph_adj_iff_exists.mp ef
  obtain ⟨h₂,y,fy,gy⟩ := lineGraph_adj_iff_exists.mp fg
  obtain ⟨h₃,z,gz,ez⟩ := lineGraph_adj_iff_exists.mp ge
  have xy : x ≠ y := by
    rintro rfl
    exact h₃ (one_other hg fx gy ex h₂ h₁.symm)
  have yz : y ≠ z := by
    rintro rfl
    exact h₁ (one_other hg gy ez fy h₃ h₂.symm)
  have zx : z ≠ x := by
    rintro rfl
    exact h₂ (one_other hg ez fx gz h₁ h₃.symm)
  let T : Finset V := {x,y,z}
  let S := (⊤ : G.Subgraph).induce (T : Set V)
  have size : S.verts.ncard = 3 := by
    change (T : Set V).ncard = 3
    rw [Set.ncard_coe_finset]
    simp [T,xy,yz,zx.symm]
  have mem (d : G.edgeSet) (a b : V) (ha : a ∈ T) (hb : b ∈ T)
      (hne : a ≠ b) (da : a ∈ d.val) (db : b ∈ d.val) : d.val ∈ S.edgeSet := by
    have eq := (Sym2.mem_and_mem_iff hne).mp ⟨da,db⟩
    have edge := d.property
    rw [eq] at edge ⊢
    exact ⟨ha,hb,edge⟩
  have sub : ({e.val,f.val,g.val} : Finset (Sym2 V)) ⊆ S.edgeSet.toFinset := by
    intro w hw
    rw [Set.mem_toFinset]
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem e z x (by simp [T]) (by simp [T]) zx ez ex
    · exact mem f x y (by simp [T]) (by simp [T]) xy fx fy
    · exact mem g y z (by simp [T]) (by simp [T]) yz gy gz
  refine ⟨S, filled hg S (.inl size) ?_⟩
  rw [size, Set.ncard_eq_toFinset_card']
  have ef' : e.val ≠ f.val := fun h => h₁ (Subtype.ext h)
  have eg' : e.val ≠ g.val := fun h => h₃.symm (Subtype.ext h)
  have fg' : f.val ≠ g.val := fun h => h₂ (Subtype.ext h)
  simpa [ef',eg',fg'] using card_le_card sub

lemma forward (hg : G.maxDegree = 2) (order : Fintype.card V ≤ 5) (bad : ¬G.lineGraph.Colorable 2) :
    ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  classical
  by_cases few : Fintype.card G.edgeSet ≤ 4
  · obtain ⟨e,f,g,a,b,c⟩ := triangle G.lineGraph few bad
    exact triangle_overfull hg a b c
  have many : 5 ≤ G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  have bound := twice_count G
  rw [hg] at bound
  have card : (⊤ : G.Subgraph).verts.ncard = 5 := by
    change (Set.univ : Set V).ncard = 5
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  refine ⟨⊤, filled hg ⊤ (.inr card) ?_⟩
  rw [card, Subgraph.edgeSet_top]
  exact many

omit [DecidableRel G.Adj] in
/-- Count endpoints in each matching of a colouring. This is the
matching bound also used in the merged proof of R1.H2. -/
lemma edge_budget {k : ℕ} (c : G.lineGraph.Coloring (Fin k)) (S : G.Subgraph) :
    S.edgeSet.ncard ≤ k * (S.verts.ncard / 2) := by
  classical
  let lift : S.edgeSet → G.edgeSet := fun e => ⟨e.val,S.edgeSet_subset e.property⟩
  let col : S.edgeSet → Fin k := fun e => c (lift e)
  let ends : S.edgeSet → Finset V := fun e => e.val.toFinset
  let part (i : Fin k) := univ.filter fun e => col e = i
  have limit (i : Fin k) : (part i).card ≤ S.verts.ncard / 2 := by
    have dis : (part i : Set S.edgeSet).PairwiseDisjoint ends := by
      intro e he f hf ne
      apply Finset.disjoint_left.mpr
      intro v ev fv
      have distinct : lift e ≠ lift f := fun h => ne (Subtype.ext (congrArg (fun w : G.edgeSet => w.val) h))
      have adj : G.lineGraph.Adj (lift e) (lift f) := lineGraph_adj_iff_exists.mpr
        ⟨distinct,v,Sym2.mem_toFinset.mp ev,Sym2.mem_toFinset.mp fv⟩
      exact c.valid adj (((mem_filter.mp he).2 : col e = i).trans (mem_filter.mp hf).2.symm)
    have sub : (part i).biUnion ends ⊆ S.verts.toFinset := by
      intro v hv
      obtain ⟨e,_,mem⟩ := mem_biUnion.mp hv
      exact Set.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge e.property (Sym2.mem_toFinset.mp mem))
    have two (e : S.edgeSet) : (ends e).card = 2 :=
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (lift e).property)
    have h := card_le_card sub
    rw [card_biUnion dis, ← Set.ncard_eq_toFinset_card'] at h
    simp only [two, sum_const, smul_eq_mul] at h
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h
  have all : ((univ : Finset S.edgeSet) : Set S.edgeSet).MapsTo col (univ : Finset (Fin k)) :=
    fun _ _ => mem_univ _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← card_univ, card_eq_sum_card_fiberwise all]
  exact (sum_le_sum (s := univ) (fun i _ => limit i)).trans (by simp)

end SmallOverfull

open SimpleGraph SmallOverfull OMA.S_wp_overfull_conjecture in
theorem OMA.solution : OMA.R_wp_overfull_conjecture_R2.H1 := by
  intro V _ G _ lower alt strict
  have hg : G.maxDegree = 2 := by omega
  have order : Fintype.card V ≤ 5 := by omega
  unfold IsClassTwo
  rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable, hg]
  constructor
  · rintro ⟨_,bad⟩
    rw [← hg]
    exact forward hg order bad
  · rintro ⟨S,hS,hmax⟩
    refine ⟨three_colors hg, ?_⟩
    rintro ⟨c⟩
    unfold IsOverfull at hS
    rw [hmax] at hS
    exact (not_le.mpr hS) (edge_budget c S)
