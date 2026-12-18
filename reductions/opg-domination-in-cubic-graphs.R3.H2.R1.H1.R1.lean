import OMAReductions.R_opg_domination_in_cubic_graphs_R3_H2_R1

/-!
# Cubic domination from the components of a closed-star deletion

The terminal step of Cheng, Shen, and Zhang deletes a closed star and uses the
unmarked weight bound on the remainder (arXiv:2611.30512). In a 3-connected
graph the six degree-two vertices of the remainder all belong to one component
or split into groups of three. This reduction isolates those two cases.
-/

open Finset
open OMA.S_opg_domination_in_cubic_graphs (IsDominating IsKConnected)

namespace OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1_H1_R1

open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem noTriangle {u v w : V} (g : 6 ≤ G.egirth)
    (uv : G.Adj u v) (vw : G.Adj v w) (wu : G.Adj w u) : False := by
  let W : G.Walk u u := .cons uv (.cons vw (.cons wu .nil))
  have cyc : W.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simp [W, SimpleGraph.Walk.tail_cons, vw.ne, wu.ne, uv.ne.symm]
    · simp [W]
  have h := g.trans (G.egirth_le_length cyc)
  norm_num [W] at h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem noSquare {u v w z : V} (g : 6 ≤ G.egirth)
    (uv : G.Adj u v) (vw : G.Adj v w) (wz : G.Adj w z) (zu : G.Adj z u)
    (uw : u ≠ w) (vz : v ≠ z) : False := by
  let W : G.Walk u u := .cons uv (.cons vw (.cons wz (.cons zu .nil)))
  have cyc : W.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simp [W, SimpleGraph.Walk.tail_cons, vw.ne, wz.ne, zu.ne, uv.ne.symm, uw.symm, vz]
    · simp [W]
  have h := g.trans (G.egirth_le_length cyc)
  norm_num [W] at h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem noPentagon {u v w y z : V} (g : 6 ≤ G.egirth)
    (uv : G.Adj u v) (vw : G.Adj v w) (wy : G.Adj w y) (yz : G.Adj y z) (zu : G.Adj z u)
    (uw : u ≠ w) (uy : u ≠ y) (vy : v ≠ y) (vz : v ≠ z) (wz : w ≠ z) : False := by
  let W : G.Walk u u := .cons uv (.cons vw (.cons wy (.cons yz (.cons zu .nil))))
  have cyc : W.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      simp [W, SimpleGraph.Walk.tail_cons, vw.ne, wy.ne, yz.ne, zu.ne, uv.ne.symm,
        uw.symm, uy.symm, vy, vz, wz]
    · simp [W]
  have h := g.trans (G.egirth_le_length cyc)
  norm_num [W] at h

private theorem outside_degree (R : Finset V) (x : {x : V // x ∉ R}) :
    (G.induce (↑R : Set V)ᶜ).degree x = (G.neighborFinset x.val \ R).card := by
  let s : Set V := (↑R : Set V)ᶜ
  have em : G.neighborFinset x.val ∩ s.toFinset = G.neighborFinset x.val \ R := by
    ext y
    simp [s]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map
    (Function.Embedding.subtype (· ∈ s)), G.map_neighborFinset_induce, em]

/-- Removing the closed star in a girth-six cubic graph leaves exactly six
degree-two vertices. Those vertices form an independent set. -/
theorem closed_star (reg : G.IsRegularOfDegree 3) (girth : 6 ≤ G.egirth) (v : V) :
    let R := insert v (G.neighborFinset v)
    let H := G.induce (↑R : Set V)ᶜ
    R.card = 4 ∧
    (∀ x, H.degree x = 2 ∨ H.degree x = 3) ∧
    ((univ : Finset {x : V // x ∉ R}).filter (fun x => H.degree x = 2)).card = 6 ∧
    ∀ x y, H.degree x = 2 → H.degree y = 2 → ¬ H.Adj x y := by
  let N := G.neighborFinset v
  let R := insert v N
  let K : Set V := (↑R : Set V)ᶜ
  let H := G.induce K
  let arm (a : V) := (G.neighborFinset a).erase v
  let B := N.biUnion arm
  have ncard : N.card = 3 := by simpa [N, SimpleGraph.card_neighborFinset_eq_degree] using reg v
  have rootNot : v ∉ N := by simp [N]
  have rcard : R.card = 4 := by simp [R, rootNot, ncard]
  have outside (a x : V) (ha : a ∈ N) (hx : x ∈ arm a) : x ∉ R := by
    obtain ⟨hv, hx'⟩ := Finset.mem_erase.mp hx
    have av : G.Adj v a := G.mem_neighborFinset v a |>.mp ha
    have ax : G.Adj a x := G.mem_neighborFinset a x |>.mp hx'
    intro h
    rcases mem_insert.mp h with h | h
    · exact hv h
    · exact noTriangle G girth av ax ((G.mem_neighborFinset v x).mp h).symm
  have separate (a b x : V) (ha : a ∈ N) (hb : b ∈ N)
      (haX : x ∈ arm a) (hbX : x ∈ arm b) : a = b := by
    by_contra hab
    have va : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    have vb : G.Adj v b := (G.mem_neighborFinset v b).mp hb
    obtain ⟨xv, hx⟩ := Finset.mem_erase.mp haX
    obtain ⟨_, hy⟩ := Finset.mem_erase.mp hbX
    exact noSquare G girth va ((G.mem_neighborFinset a x).mp hx)
      ((G.mem_neighborFinset b x).mp hy).symm vb.symm xv.symm hab
  have bOut : B ⊆ (univ \ R) := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, outside a x ha hx⟩
  have bCard : B.card = 6 := by
    have hd : (↑N : Set V).PairwiseDisjoint arm := by
      intro a ha b hb hab
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      exact hab (separate a b x ha hb hx hy)
    rw [show B = N.biUnion arm from rfl, Finset.card_biUnion hd]
    have size (a : V) (ha : a ∈ N) : (arm a).card = 2 := by
      have av : G.Adj v a := (G.mem_neighborFinset v a).mp ha
      have hmem := (G.mem_neighborFinset a v).mpr av.symm
      rw [show arm a = (G.neighborFinset a).erase v from rfl, card_erase_of_mem hmem,
        SimpleGraph.card_neighborFinset_eq_degree, reg]
    rw [Finset.sum_congr rfl size, Finset.sum_const, ncard]
    decide
  have intersection (x : K) :
      (G.neighborFinset x.val ∩ R).card = if x.val ∈ B then 1 else 0 := by
    have xv : x.val ≠ v := fun eq => x.property (mem_insert.mpr (Or.inl eq))
    have nv : ¬ G.Adj x.val v := fun link =>
      x.property (mem_insert.mpr (Or.inr ((G.mem_neighborFinset v x.val).mpr link.symm)))
    have same (a : V) (ha : a ∈ G.neighborFinset x.val ∩ R) :
        a ∈ N ∧ x.val ∈ arm a := by
      obtain ⟨hax, haR⟩ := mem_inter.mp ha
      have link := (G.mem_neighborFinset x.val a).mp hax
      rcases mem_insert.mp haR with ha | ha
      · exact (nv (ha ▸ link)).elim
      · exact ⟨ha, mem_erase.mpr ⟨xv, (G.mem_neighborFinset a x.val).mpr link.symm⟩⟩
    by_cases hxB : x.val ∈ B
    · obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hxB
      have haI : a ∈ G.neighborFinset x.val ∩ R :=
        mem_inter.mpr ⟨(G.mem_neighborFinset x.val a).mpr
          ((G.mem_neighborFinset a x.val).mp (mem_erase.mp hax).2).symm, mem_insert_of_mem ha⟩
      have hi : G.neighborFinset x.val ∩ R = {a} := by
        ext z
        simp only [mem_singleton]
        constructor
        · intro hz
          exact separate z a x.val (same z hz).1 ha (same z hz).2 hax
        · rintro rfl
          exact haI
      simp [hi, hxB]
    · have hi : G.neighborFinset x.val ∩ R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hxB (mem_biUnion.mpr ⟨a, (same a ha).1, (same a ha).2⟩)
      simp [hi, hxB]
  have exactDegree (x : K) : H.degree x = if x.val ∈ B then 2 else 3 := by
    have h := outside_degree G R x
    change H.degree x = _ at h
    rw [h, card_sdiff, SimpleGraph.card_neighborFinset_eq_degree, reg,
      Finset.inter_comm, intersection]
    split <;> decide
  have degreeMem (x : K) : H.degree x = 2 ↔ x.val ∈ B := by
    rw [exactDegree]
    split <;> simp_all
  have count : ((univ : Finset K).filter (fun x => H.degree x = 2)).card = 6 := by
    have eq : ((univ : Finset K).filter (fun x => H.degree x = 2)).map
        (Function.Embedding.subtype (· ∈ K)) = B := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, degreeMem,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, (mem_sdiff.mp (bOut hx)).2⟩, hx, rfl⟩
    simpa using congrArg Finset.card eq |>.trans bCard
  change R.card = 4 ∧ _ ∧ _ ∧ _
  refine ⟨rcard, fun x => ?_, count, ?_⟩
  · rw [exactDegree]
    split <;> simp
  intro x y hdx hdy link
  obtain ⟨a, ha, hax⟩ := mem_biUnion.mp ((degreeMem x).mp hdx)
  obtain ⟨b, hb, hby⟩ := mem_biUnion.mp ((degreeMem y).mp hdy)
  have xy : G.Adj x.val y.val := link
  have ax := (G.mem_neighborFinset a x.val).mp (mem_erase.mp hax).2
  have by' := (G.mem_neighborFinset b y.val).mp (mem_erase.mp hby).2
  by_cases hab : a = b
  · subst b
    exact noTriangle G girth ax xy by'.symm
  · have va := (G.mem_neighborFinset v a).mp ha
    have vb := (G.mem_neighborFinset v b).mp hb
    have ay : a ≠ y.val := fun he => (outside b y.val hb hby) (he ▸ mem_insert_of_mem ha)
    have xb : x.val ≠ b := fun he => (outside a x.val ha hax) (he.symm ▸ mem_insert_of_mem hb)
    exact noPentagon G girth va ax xy by'.symm vb.symm
      (mem_erase.mp hax).1.symm (mem_erase.mp hby).1.symm ay hab xb

/-- A cubic closed star has three distinct attachment vertices in every
component of its induced remainder when the original graph is 3-connected. -/
theorem three_ports (reg : G.IsRegularOfDegree 3) (girth : 6 ≤ G.egirth)
    (connected : IsKConnected G 3) (v : V) :
    let R := insert v (G.neighborFinset v)
    let K : Set V := (↑R : Set V)ᶜ
    let H := G.induce K
    ∀ x : K, 3 ≤ ((univ : Finset K).filter
      (fun y => H.Reachable x y ∧ H.degree y = 2)).card := by
  let N := G.neighborFinset v
  let R := insert v N
  let K : Set V := (↑R : Set V)ᶜ
  let H := G.induce K
  change ∀ x : K, _
  intro x
  let P : Finset K := univ.filter (fun y => H.Reachable x y ∧ H.degree y = 2)
  let S : Finset V := N.filter (fun a => ∃ y : K, H.Reachable x y ∧ G.Adj a y.val)
  have type (y : K) : H.degree y = 2 ∨ H.degree y = 3 :=
    (closed_star G reg girth v).2.1 y
  have port (a : V) (ha : a ∈ S) : ∃ y : P, G.Adj a y.val.val := by
    obtain ⟨haN, y, reach, adj⟩ := mem_filter.mp ha
    have hmem : a ∈ G.neighborFinset y.val ∩ R :=
      mem_inter.mpr ⟨(G.mem_neighborFinset y.val a).mpr adj.symm, mem_insert_of_mem haN⟩
    have hpos : 0 < (G.neighborFinset y.val ∩ R).card :=
      card_pos.mpr ⟨a, hmem⟩
    have eq := outside_degree G R y
    change H.degree y = _ at eq
    rw [card_sdiff, inter_comm R, G.card_neighborFinset_eq_degree, reg] at eq
    have deg : H.degree y = 2 := by have := type y; omega
    exact ⟨⟨y, mem_filter.mpr ⟨mem_univ _, reach, deg⟩⟩, adj⟩
  let f (a : S) : P := Classical.choose (port a.val a.property)
  have hf (a : S) : G.Adj a.val (f a).val.val := Classical.choose_spec (port a.val a.property)
  have count : S.card ≤ P.card := by
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      by_contra diff
      have av := (G.mem_neighborFinset v a.val).mp (mem_filter.mp a.property).1
      have bv := (G.mem_neighborFinset v b.val).mp (mem_filter.mp b.property).1
      have hv : v ≠ (f a).val.val := fun h =>
        (f a).val.property (mem_insert.mpr (Or.inl h.symm))
      have rb := hf b
      rw [← eq] at rb
      exact noSquare G girth av (hf a) rb.symm bv.symm hv diff
    simpa using Fintype.card_le_of_injective f inj
  change 3 ≤ P.card
  by_contra! hsmall
  have hconn := connected.2 S (by omega)
  let Rem : Set V := (↑S : Set V)ᶜ
  let J := G.induce Rem
  let x' : Rem := ⟨x.val, fun hx => x.property (mem_insert_of_mem (mem_filter.mp hx).1)⟩
  let v' : Rem := ⟨v, fun hv =>
    ((G.mem_neighborFinset v v).mp (mem_filter.mp hv).1).ne rfl⟩
  let Reach (z : Rem) : Prop := ∃ y : K, y.val = z.val ∧ H.Reachable x y
  have preserve {z w : Rem} (edge : J.Adj z w) (hz : Reach z) : Reach w := by
    obtain ⟨y, ye, hy⟩ := hz
    have e : G.Adj y.val w.val := ye ▸ edge
    have hw : w.val ∉ R := by
      intro h
      rcases mem_insert.mp h with same | arm
      · have link : G.Adj v y.val := same ▸ e.symm
        exact y.property (mem_insert_of_mem ((G.mem_neighborFinset v y.val).mpr link))
      · exact w.property (mem_filter.mpr ⟨arm, y, hy, e.symm⟩)
    exact ⟨⟨w.val, hw⟩, rfl, hy.trans (SimpleGraph.Adj.reachable (G := H) e)⟩
  have along {z w : Rem} (walk : J.Walk z w) : Reach z → Reach w := by
    induction walk with
    | nil => exact id
    | cons adj rest ih => exact fun h => ih (preserve adj h)
  obtain ⟨walk⟩ := hconn x' v'
  obtain ⟨y, ye, _⟩ := along walk ⟨x, rfl, SimpleGraph.Reachable.rfl⟩
  exact y.property (mem_insert.mpr (Or.inl ye))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem girth_induce (s : Set V) (h : 6 ≤ G.egirth) :
    6 ≤ (G.induce s).egirth := by
  let e : G.induce s ↪g G :=
    { toEmbedding := Function.Embedding.subtype (· ∈ s), map_rel_iff' := Iff.rfl }
  apply SimpleGraph.le_egirth.mpr
  intro a w cyc
  simpa using h.trans (SimpleGraph.egirth_le_length (cyc.map (f := e.toHom) e.injective))

/-- Adding the center of a deleted closed star dominates all four removed
vertices as well as retaining domination in the remainder. -/
theorem add_star_center (v : V) (R : Finset V)
    (eq : R = insert v (G.neighborFinset v))
    (D : Finset {x : V // x ∉ R})
    (dom : IsDominating (G.induce (↑R : Set V)ᶜ) D) :
    ∃ Q : Finset V, IsDominating G Q ∧ Q.card ≤ D.card+1 := by
  let E := D.map (Function.Embedding.subtype (· ∉ R))
  refine ⟨insert v E, ?_, by simpa [E, Nat.add_comm] using card_insert_le v E⟩
  intro x
  by_cases h : x ∈ R
  · rw [eq, mem_insert] at h
    rcases h with rfl | hx
    · exact Or.inl (mem_insert_self _ _)
    · exact Or.inr ⟨v, mem_insert_self _ _, ((G.mem_neighborFinset v x).mp hx).symm⟩
  let y : {x : V // x ∉ R} := ⟨x, h⟩
  rcases dom y with hy | ⟨z, hz, link⟩
  · exact Or.inl (mem_insert_of_mem (mem_map.mpr ⟨y, hy, rfl⟩))
  · exact Or.inr ⟨z.val, mem_insert_of_mem (mem_map.mpr ⟨z, hz, rfl⟩), link⟩

private theorem component_degree (C : G.ConnectedComponent) (x : C.supp) :
    (G.induce C.supp).degree x = G.degree x.val := by
  apply G.degree_induce_of_neighborSet_subset
  intro y hy
  exact C.mem_supp_of_adj_mem_supp x.property hy

/-- Decompose the cardinality of a finite set by the connected components. -/
private theorem sum_support_fibers (B : Finset V) :
    (∑ C : G.ConnectedComponent, (B.filter (fun x => x ∈ C.supp)).card) = B.card := by
  let f (C : G.ConnectedComponent) := B.filter (fun x => x ∈ C.supp)
  have disj : (↑(univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint f := by
    intro A _ C _ ne
    apply Finset.disjoint_left.mpr
    intro x ha hc
    exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hc).2)
  have eq : (univ : Finset G.ConnectedComponent).biUnion f = B := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, f, mem_filter]
    constructor
    · rintro ⟨_, hx, _⟩
      exact hx
    · intro hx
      exact ⟨G.connectedComponentMk x, hx, rfl⟩
  calc
    (∑ C : G.ConnectedComponent, (B.filter (fun x => x ∈ C.supp)).card) =
        ∑ C, (f C).card := rfl
    _ = ((univ : Finset G.ConnectedComponent).biUnion f).card :=
      (Finset.card_biUnion disj).symm
    _ = B.card := congrArg Finset.card eq

private theorem sum_card_components :
    (∑ C : G.ConnectedComponent, Fintype.card C.supp) = Fintype.card V := by
  have eq (C : G.ConnectedComponent) : Fintype.card C.supp =
      ((univ : Finset V).filter (fun x => x ∈ C.supp)).card := by
    exact Fintype.card_of_subtype _ (fun x => by simp)
  simp_rw [eq]
  simpa using sum_support_fibers G (univ : Finset V)

private theorem count_component_ports (C : G.ConnectedComponent) :
    ((univ : Finset C.supp).filter (fun x => (G.induce C.supp).degree x = 2)).card =
    ((univ : Finset V).filter (fun x => G.degree x = 2 ∧ x ∈ C.supp)).card := by
  let f := Function.Embedding.subtype (· ∈ C.supp)
  have eq : ((univ : Finset C.supp).filter (fun x => (G.induce C.supp).degree x = 2)).map f =
      (univ : Finset V).filter (fun x => G.degree x = 2 ∧ x ∈ C.supp) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, component_degree,
      Function.Embedding.subtype_apply, f]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hd, hm⟩
      exact ⟨⟨x, hm⟩, hd, rfl⟩
  rw [← eq, card_map]

/-- Componentwise domination certificates add, including the degree-two
contribution to the Cheng–Shen–Zhang weight. -/
theorem sum_component_budgets
    (h : ∀ C : G.ConnectedComponent, ∃ D : Finset C.supp,
      IsDominating (G.induce C.supp) D ∧
      12 * D.card ≤ 4 * Fintype.card C.supp +
        ((univ : Finset C.supp).filter (fun x => (G.induce C.supp).degree x = 2)).card) :
    ∃ D : Finset V, IsDominating G D ∧
      12 * D.card ≤ 4 * Fintype.card V +
        ((univ : Finset V).filter (fun x => G.degree x = 2)).card := by
  choose D dom budget using h
  let lift (C : G.ConnectedComponent) := (D C).map (Function.Embedding.subtype (· ∈ C.supp))
  let Q := (univ : Finset G.ConnectedComponent).biUnion lift
  have cardQ : Q.card ≤ ∑ C : G.ConnectedComponent, (D C).card := by
    simpa [Q, lift] using card_biUnion_le (s := (univ : Finset G.ConnectedComponent)) (t := lift)
  have countD :
      (∑ C : G.ConnectedComponent,
        ((univ : Finset C.supp).filter (fun x => (G.induce C.supp).degree x = 2)).card) =
        ((univ : Finset V).filter (fun x => G.degree x = 2)).card := by
    simp_rw [count_component_ports]
    simpa only [Finset.filter_filter] using
      sum_support_fibers G ((univ : Finset V).filter (fun x => G.degree x = 2))
  have hb := Finset.sum_le_sum (s := (univ : Finset G.ConnectedComponent))
    (fun C _ => budget C)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_card_components, countD] at hb
  refine ⟨Q, ?_, (Nat.mul_le_mul_left 12 cardQ).trans hb⟩
  intro x
  let C := G.connectedComponentMk x
  let y : C.supp := ⟨x, rfl⟩
  have transport {z : C.supp} (hz : z ∈ D C) : z.val ∈ Q :=
    Finset.mem_biUnion.mpr ⟨C, mem_univ _, mem_map.mpr ⟨z, hz, rfl⟩⟩
  rcases dom C y with hy | ⟨z, hz, link⟩
  · exact Or.inl (transport hy)
  · exact Or.inr ⟨z.val, transport hz, link⟩

/-- If the six-port remainder is disconnected, each component has exactly
three ports. In particular a cubic component cannot be hidden in the split. -/
theorem disconnected_star_ports (reg : G.IsRegularOfDegree 3) (girth : 6 ≤ G.egirth)
    (connected : IsKConnected G 3) (v : V) :
    let R := insert v (G.neighborFinset v)
    let K : Set V := (↑R : Set V)ᶜ
    let H := G.induce K
    ¬ H.Connected → ∀ C : H.ConnectedComponent,
      ((univ : Finset C.supp).filter (fun u => (H.induce C.supp).degree u = 2)).card = 3 := by
  let R := insert v (G.neighborFinset v)
  let K : Set V := (↑R : Set V)ᶜ
  let H := G.induce K
  change ¬ H.Connected → _
  intro hc C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have another : ∃ y : K, ¬ H.Reachable x y := by
    by_contra! h
    exact hc { preconnected := fun u w => (h u).symm.trans (h w), nonempty := ⟨x⟩ }
  obtain ⟨y, hy⟩ := another
  let ports (z : K) : Finset K := univ.filter (fun w => H.Reachable z w ∧ H.degree w = 2)
  have px : 3 ≤ (ports x).card := three_ports G reg girth connected v x
  have py : 3 ≤ (ports y).card := three_ports G reg girth connected v y
  have disj : Disjoint (ports x) (ports y) := by
    refine Finset.disjoint_left.mpr fun z xz yz => ?_
    exact hy ((mem_filter.mp xz).2.1.trans (mem_filter.mp yz).2.1.symm)
  have subset : ports x ∪ ports y ⊆ (univ : Finset K).filter (fun z => H.degree z = 2) := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    all_goals exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2⟩
  have hle := card_le_card subset
  have six := (closed_star G reg girth v).2.2.1
  change ((univ : Finset K).filter (fun z => H.degree z = 2)).card = 6 at six
  rw [card_union_of_disjoint disj, six] at hle
  have exactly : (ports x).card = 3 := by omega
  have eq : (univ : Finset K).filter (fun z => H.degree z = 2 ∧ z ∈ C.supp) = ports x := by
    ext z
    simp only [mem_filter, mem_univ, true_and, ports]
    have mem : z ∈ C.supp ↔ H.Reachable x z := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hx, eq_comm,
        SimpleGraph.ConnectedComponent.eq]
    rw [mem, and_comm]
  rw [count_component_ports, eq]
  exact exactly

end

/-- A connected component on one side of a disconnected star deletion. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.Connected → 6 ≤ H.egirth →
    (∀ x, H.degree x = 2 ∨ H.degree x = 3) →
    ((univ : Finset W).filter (fun x => H.degree x = 2)).card = 3 →
    (∀ x y, H.degree x = 2 → H.degree y = 2 → ¬ H.Adj x y) →
    ∃ D : Finset W, IsDominating H D ∧ 12 * D.card ≤ 4 * Fintype.card W + 3

/-- A connected star remainder of an original order divisible by six. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.Connected → 6 ≤ H.egirth → Fintype.card W % 6 = 2 →
    (∀ x, H.degree x = 2 ∨ H.degree x = 3) →
    ((univ : Finset W).filter (fun x => H.degree x = 2)).card = 6 →
    (∀ x y, H.degree x = 2 → H.degree y = 2 → ¬ H.Adj x y) →
    ∃ D : Finset W, IsDominating H D ∧ 12 * D.card ≤ 4 * Fintype.card W + 6

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1.H1 := by
  classical
  intro part whole V _ _ G _ regular connected div _ girth
  have hV := connected.1
  let v : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  let R := insert v (G.neighborFinset v)
  let K : Set V := (↑R : Set V)ᶜ
  let H := G.induce K
  obtain ⟨removed, degree, ports, independent⟩ := closed_star G regular girth v
  have hR : R.card = 4 := removed
  have hK : Fintype.card K = Fintype.card V - 4 := by
    change Fintype.card (↥((↑R : Set V)ᶜ)) = _
    rw [Fintype.card_compl_set]
    have hsub : Fintype.card (↥((↑R : Set V))) = R.card :=
      Fintype.card_of_subtype R (fun _ => Iff.rfl)
    rw [hsub, hR]
  have hmod : Fintype.card K % 6 = 2 := by
    rw [hK]
    have hdiv := Nat.mod_eq_zero_of_dvd div
    omega
  have hhigh : 6 ≤ H.egirth := girth_induce G K girth
  have hsol : ∃ D : Finset K, IsDominating H D ∧
      12*D.card ≤ 4*Fintype.card K+6 := by
    by_cases h : H.Connected
    · exact whole K H h hhigh hmod degree ports independent
    · have all : ∀ C : H.ConnectedComponent, ∃ D : Finset C.supp,
          IsDominating (H.induce C.supp) D ∧
          12*D.card ≤ 4*Fintype.card C.supp +
            ((univ : Finset C.supp).filter (fun x => (H.induce C.supp).degree x = 2)).card := by
        intro C
        have three := disconnected_star_ports G regular girth connected v h C
        rw [three]
        exact part C.supp (H.induce C.supp) C.connected_toSimpleGraph
          (girth_induce H C.supp hhigh) (fun x => by rw [component_degree]; exact degree x.val)
          three (fun x y hx hy link => by
            rw [component_degree] at hx hy
            exact independent x.val y.val hx hy link)
      obtain ⟨D, dom, budget⟩ := sum_component_budgets H all
      change ((univ : Finset K).filter (fun x => H.degree x=2)).card = 6 at ports
      rw [ports] at budget
      exact ⟨D, dom, budget⟩
  obtain ⟨D, dom, budget⟩ := hsol
  obtain ⟨Q, good, cost⟩ := add_star_center G v R rfl D dom
  exact ⟨Q, good, by omega⟩

end OMA.R_opg_domination_in_cubic_graphs_R3_H2_R1_H1_R1
