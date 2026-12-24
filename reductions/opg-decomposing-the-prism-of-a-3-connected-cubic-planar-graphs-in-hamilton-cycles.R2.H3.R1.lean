import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2

-- Reduction opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R2.H3.R1 of step opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R2.H3
-- Credit: @bravehon8690

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H3_R1

/- The base graph test uses only four horizontal subgraphs (two are complements).
For one color, choose paths q to a root in the union of the layers. A possible
component indicator on the prism has sheet difference d. This vanishes on rungs
and is constant on common edges. Tag the second-layer edges by the coboundary
of d, the first-layer edges by zero. The test asks that every nonzero d be
detected by a nonzero sum around some q u, uv, q v circuit. For tree paths
these are fundamental cycle checks over the field with two elements.
We prove both directions of this criterion, without planarity or finiteness.
For order at least 40, the two existence problems left are on the base graph only. The bipartite
family is motivated by the result in the article S0012365X04002122 (Discrete Mathematics).
At order 38 we verify two complementary Hamilton cycles for each of six explicit graphs,
leaving only their classification. Larger non-bipartite graphs remain open. -/
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles
open SimpleGraph
variable {V : Type}

private lemma const_iff [Nonempty V] (G : SimpleGraph V) :
    G.Connected ↔ ∀ f : V → ZMod 2, (∀ u v, G.Adj u v → f u = f v) →
      ∀ u v, f u = f v := by
  classical
  constructor
  · intro h f e u v
    obtain ⟨p⟩ := h.preconnected u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (e _ _ h).trans ih
  intro h
  constructor
  intro u v
  let f := fun x => if G.Reachable u x then (0 : ZMod 2) else 1
  have he : ∀ a b, G.Adj a b → f a = f b := by
    intro a b hab
    have eq : G.Reachable u a ↔ G.Reachable u b :=
      ⟨fun ha => ha.trans hab.reachable, fun hb => hb.trans hab.reachable.symm⟩
    simp only [f,eq]
  by_contra hn
  have hh := h f he u v
  simp [f,hn] at hh

private lemma telescope {G : SimpleGraph V} {f : V → ZMod 2} {z : Sym2 V → ZMod 2}
    (h : ∀ u v, G.Adj u v → z s(u,v) = f u + f v)
    {x y : V} (p : G.Walk x y) : (p.edges.map z).sum = f x + f y := by
  induction p with
  | nil => simp [CharTwo.add_self_eq_zero]
  | @cons a b _ e p ih =>
    rw [Walk.edges_cons,List.map_cons,List.sum_cons,h a b e,ih,add_assoc,
      ← add_assoc (f b),CharTwo.add_self_eq_zero,zero_add]

private lemma sum_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b
  decide

/-- The fixed walks can be tree paths. When the tag sum along a closed walk is odd,
the lifted cut with the proposed sheet difference is impossible. -/
theorem parity_criterion [Nonempty V] (A : Fin 2 → SimpleGraph V) (rung : V → Bool)
    (L : SimpleGraph (V × Fin 2)) (adj : ∀ (x y : V × Fin 2), L.Adj x y ↔
      (x.2 = y.2 ∧ (A x.2).Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ rung x.1 = true)) :
    L.Connected ↔ ∃ (o : V) (q : ∀ v, (A 0 ⊔ A 1).Walk v o),
      ∀ d : V → ZMod 2, d ≠ 0 → (∀ v, rung v = true → d v = 0) →
        (∀ u v, (A 0).Adj u v → (A 1).Adj u v → d u = d v) →
        ∃ z : Sym2 V → ZMod 2,
          (∀ u v, (A 0).Adj u v → z s(u,v) = 0) ∧
          (∀ u v, (A 1).Adj u v → z s(u,v) = d u + d v) ∧
          ∃ u v, (A 0 ⊔ A 1).Adj u v ∧
            ((q u).edges.map z).sum ≠ z s(u,v) + ((q v).edges.map z).sum := by
  classical
  let U := A 0 ⊔ A 1
  constructor
  · intro h
    have hu : U.Connected := by
      apply (const_iff U).mpr
      intro f hf x y
      have hh := (const_iff L).mp h (fun a => f a.1)
      refine hh ?_ (x,0) (y,0)
      rintro ⟨u,i⟩ ⟨v,j⟩ e
      rcases (adj _ _).mp e with ⟨_,ha⟩|⟨eq,_⟩
      · apply hf
        change (A i).Adj u v at ha
        fin_cases i
        · exact Or.inl ha
        · exact Or.inr ha
      · exact congrArg f eq
    let o := Classical.choice ‹Nonempty V›
    let q (v : V) := Classical.choice (hu.preconnected v o)
    refine ⟨o,q,?_⟩
    intro d hd hr hc
    let z : Sym2 V → ZMod 2 := Sym2.lift ⟨fun u v =>
        if (A 1).Adj u v then d u + d v else 0, by
          intro u v
          dsimp only
          rw [adj_comm (A 1) u v, add_comm (d u)]⟩
    have z0 : ∀ u v, (A 0).Adj u v → z s(u,v) = 0 := by
      intro u v ha
      change (if (A 1).Adj u v then d u + d v else 0) = 0
      split
      · exact (sum_zero _ _).mpr (hc u v ha (by assumption))
      · rfl
    have z1 : ∀ u v, (A 1).Adj u v → z s(u,v) = d u + d v := by
      intro u v ha
      exact if_pos ha
    refine ⟨z,z0,z1,?_⟩
    by_contra! bad
    let t (v : V) := ((q v).edges.map z).sum
    let f (x : V × Fin 2) := t x.1 + if x.2 = 0 then 0 else d x.1
    have hf : ∀ x y, L.Adj x y → f x = f y := by
      rintro ⟨u,i⟩ ⟨v,j⟩ e
      rw [adj] at e
      change (i = j ∧ (A i).Adj u v) ∨ (u = v ∧ i ≠ j ∧ rung u = true) at e
      rcases e with ⟨rfl,ha⟩|⟨rfl,_,hrung⟩
      · fin_cases i
        · have ht : t u = z s(u,v) + t v := bad u v (Or.inl ha)
          simp [f,ht,z0 u v ha]
        · have ht : t u = z s(u,v) + t v := bad u v (Or.inr ha)
          simp only [f, if_neg (show (⟨1,by decide⟩ : Fin 2) ≠ 0 by decide), ht, z1 u v ha]
          rw [show d u + d v + t v + d u = t v + d v + (d u + d u) by ac_rfl,
            CharTwo.add_self_eq_zero, add_zero]
      · simp [f,hr u hrung]
    apply hd
    funext v
    have eq := (const_iff L).mp h f hf (v,1) (v,0)
    simpa [f] using eq
  rintro ⟨o,q,test⟩
  apply (const_iff L).mpr
  intro f hf
  have step (i : Fin 2) (u v : V) (ha : (A i).Adj u v) : f (u,i) = f (v,i) :=
    hf _ _ ((adj _ _).mpr (Or.inl ⟨rfl,ha⟩))
  let d (v : V) := f (v,0) + f (v,1)
  have hd : d = 0 := by
    by_contra hn
    have hr (v : V) (hv : rung v = true) : d v = 0 :=
      (sum_zero _ _).mpr (hf _ _ ((adj _ _).mpr (Or.inr ⟨rfl,Fin.zero_ne_one,hv⟩)))
    have hc (u v : V) (a : (A 0).Adj u v) (b : (A 1).Adj u v) : d u = d v :=
      congrArg₂ (· + ·) (step 0 u v a) (step 1 u v b)
    obtain ⟨z,z0,z1,u,v,e,hne⟩ := test d hn hr hc
    let g (w : V) := f (w,0)
    have he : ∀ x y, U.Adj x y → z s(x,y) = g x + g y := by
      rintro x y (h|h)
      · rw [z0 x y h,show g x = g y from step 0 x y h,CharTwo.add_self_eq_zero]
      · rw [z1 x y h]
        unfold d g
        rw [step 1 x y h,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    apply hne
    rw [telescope he (q u),telescope he (q v),he u v e,add_assoc,
        ← add_assoc (g v),CharTwo.add_self_eq_zero,zero_add]
  have same (v : V) : f (v,0) = f (v,1) := (sum_zero _ _).mp (congrFun hd v)
  have lift (v : V) (i : Fin 2) : f (v,i) = f (v,0) := by
    fin_cases i
    · rfl
    · exact (same v).symm
  have linked (v : V) : f (v,0) = f (o,0) := by
    have aux {x y : V} (p : U.Walk x y) : f (x,0) = f (y,0) := by
      induction p with
      | nil => rfl
      | @cons a b _ e p ih =>
        refine Eq.trans ?_ ih
        rcases e with h|h
        · exact step 0 a b h
        · exact (same a).trans ((step 1 a b h).trans (same b).symm)
    exact aux (q v)
  rintro ⟨x,i⟩ ⟨y,j⟩
  exact ((lift x i).trans (linked x)).trans ((lift y j).trans (linked y)).symm

-- Neighbor counting, spanning cycle extraction, and the complementary coloring
-- argument adapted from @zepedroc, reductions/opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R2.H2.R1.lean.
private theorem ncard_lift_neighbors [Finite V]
    (A : Fin 2 → SimpleGraph V) (rung : V → Bool) (L : SimpleGraph (V × Fin 2))
    (adj : ∀ (x y : V × Fin 2), L.Adj x y ↔
      (x.2 = y.2 ∧ (A x.2).Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ rung x.1 = true)) (v : V) (i : Fin 2) :
    (L.neighborSet (v, i)).ncard =
      ((A i).neighborSet v).ncard + if rung v then 1 else 0 := by
  let horizontal := (fun w : V => (w, i)) '' (A i).neighborSet v
  let vertical := (fun j : Fin 2 => (v, j)) '' {j | i ≠ j ∧ rung v = true}
  have hsplit : L.neighborSet (v, i) = horizontal ∪ vertical := by
    ext w
    rcases w with ⟨w, j⟩
    simp only [mem_neighborSet, adj, Set.mem_union, horizontal, vertical,
      Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h, ha⟩ | ⟨h, hj, hr⟩)
      · exact Or.inl ⟨w, ha, rfl, h⟩
      · exact Or.inr ⟨j, ⟨hj, hr⟩, h, rfl⟩
    · rintro (⟨w', ha, rfl, h⟩ | ⟨j', ⟨hj, hr⟩, h, rfl⟩)
      · exact Or.inl ⟨h, ha⟩
      · exact Or.inr ⟨h, hj, hr⟩
  have hdis : Disjoint horizontal vertical := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, _, rfl⟩ ⟨j, hj, heq⟩
    exact hj.1 (congrArg Prod.snd heq).symm
  rw [hsplit, Set.ncard_union_eq hdis]
  unfold horizontal vertical
  rw [Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  cases rung v
  · simp
  · have hsingle : {j : Fin 2 | i ≠ j ∧ true = true} = {1 - i} := by
      ext j
      fin_cases i <;> fin_cases j <;> simp
    rw [hsingle]
    simp

private theorem spanningCycle [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v, (G.neighborSet v).ncard = 2) (x : V) :
    ∃ p : G.Walk x x, p.IsHamiltonianCycle ∧
      ∀ u v, s(u, v) ∈ p.edges ↔ G.Adj u v := by
  have hn : (G.neighborSet x).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by simp [hdeg])
  have hcyc : G.IsCycles := fun {_} _ => hdeg _
  let cc := G.connectedComponentMk x
  have hx : x ∈ cc.supp := (cc.mem_supp_iff x).mpr rfl
  obtain ⟨p, hp, hs⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx hn
  have hv : ∀ w, w ∈ p.support := by
    intro w
    rw [← p.mem_verts_toSubgraph, hs, cc.mem_supp_iff]
    exact ConnectedComponent.eq.mpr (hconn.preconnected w x)
  have htail : ∀ w, w ∈ p.tail.support := by
    intro w
    by_cases hw : w = x
    · subst w
      exact p.tail.end_mem_support
    · have hmem := hv w
      rw [← p.cons_support_tail hp.not_nil, List.mem_cons] at hmem
      exact hmem.resolve_left hw
  refine ⟨p, ⟨hp, hp.isPath_tail.isHamiltonian_of_mem htail⟩, ?_⟩
  intro u v
  have heq : p.toSubgraph.neighborSet u = G.neighborSet u :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u) (by
      rw [hp.ncard_neighborSet_toSubgraph_eq_two (hv u), hdeg])
  rw [← Walk.adj_toSubgraph_iff_mem_edges]
  change v ∈ p.toSubgraph.neighborSet u ↔ v ∈ G.neighborSet u
  rw [heq]

/-- A certificate produces two complementary spanning cycles in the prism. -/
private theorem decompose [Nonempty V] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (h : let passes := fun (A : Fin 2 → SimpleGraph V) (rung : V → Bool) =>
    ∃ (o : V) (q : ∀ v, (A 0 ⊔ A 1).Walk v o),
      ∀ d : V → ZMod 2, d ≠ 0 → (∀ v, rung v = true → d v = 0) →
        (∀ u v, (A 0).Adj u v → (A 1).Adj u v → d u = d v) →
        ∃ z : Sym2 V → ZMod 2,
          (∀ u v, (A 0).Adj u v → z s(u,v) = 0) ∧
          (∀ u v, (A 1).Adj u v → z s(u,v) = d u + d v) ∧
          ∃ u v, (A 0 ⊔ A 1).Adj u v ∧
            ((q u).edges.map z).sum ≠ z s(u,v) + ((q v).edges.map z).sum
  ∃ (A : Fin 2 → SimpleGraph V) (rung : V → Bool),
    (∀ i, A i ≤ G) ∧
    (∀ i v, ((A i).neighborSet v).ncard = if rung v then 1 else 2) ∧
    passes A rung ∧ passes (fun i => G \ A i) (fun v => !rung v)) : HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨A, rung, hle, hdegree, hred, hblue⟩ := h
  let B : Fin 2 → SimpleGraph V := fun i => G \ A i
  let liftColor (A : Fin 2 → SimpleGraph V) (rung : V → Bool) : SimpleGraph (V × Fin 2) :=
    { Adj x y :=
        (x.2 = y.2 ∧ (A x.2).Adj x.1 y.1) ∨
          (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ rung x.1 = true)
      symm := ⟨by
        rintro ⟨u, i⟩ ⟨v, j⟩ (⟨rfl, h⟩ | ⟨rfl, hne, h⟩)
        · exact Or.inl ⟨rfl, h.symm⟩
        · exact Or.inr ⟨rfl, hne.symm, h⟩⟩
      loopless := ⟨by simp⟩ }
  let R := liftColor A rung
  let U := liftColor B (fun v => !rung v)
  let P := G □ (⊤ : SimpleGraph (Fin 2))
  have hpartition (u v : V × Fin 2) :
      (R.Adj u v ∨ U.Adj u v ↔ P.Adj u v) ∧ ¬(R.Adj u v ∧ U.Adj u v) := by
    have hsub : (A u.2).Adj u.1 v.1 → G.Adj u.1 v.1 := fun h => hle u.2 h
    simp only [R, U, P, liftColor, boxProd_adj, top_adj, B, sdiff_adj]
    cases rung u.1 <;> simp <;> tauto
  have hRP : R ≤ P := fun u v h => (hpartition u v).1.mp (Or.inl h)
  have hUP : U ≤ P := fun u v h => (hpartition u v).1.mp (Or.inr h)
  have hred_degree (v : V × Fin 2) : (R.neighborSet v).ncard = 2 := by
    obtain ⟨v, i⟩ := v
    change ((liftColor A rung).neighborSet (v, i)).ncard = 2
    rw [ncard_lift_neighbors A rung R (fun _ _ => Iff.rfl), hdegree]
    cases rung v <;> rfl
  have hblue_degree (v : V × Fin 2) : (U.neighborSet v).ncard = 2 := by
    obtain ⟨v, i⟩ := v
    have hsum : ((B i).neighborSet v).ncard + ((A i).neighborSet v).ncard = 3 := by
      change ((G \ A i).neighborSet v).ncard + _ = 3
      have hsubset : (A i).neighborSet v ⊆ G.neighborSet v := fun _ h => hle i h
      rw [neighborSet_sdiff, Set.ncard_sdiff_add_ncard_of_subset hsubset,
        Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree]
      exact hreg v
    change ((liftColor B (fun v => !rung v)).neighborSet (v, i)).ncard = 2
    rw [ncard_lift_neighbors B (fun v => !rung v) U (fun _ _ => Iff.rfl)]
    cases hr : rung v
    · have hA : ((A i).neighborSet v).ncard = 2 := by simpa [hr] using hdegree i v
      have hB : ((B i).neighborSet v).ncard = 1 := by omega
      simp [hB]
    · have hA : ((A i).neighborSet v).ncard = 1 := by simpa [hr] using hdegree i v
      have hB : ((B i).neighborSet v).ncard = 2 := by omega
      simp [hB]
  let x : V × Fin 2 := (Classical.choice ‹Nonempty V›, 0)
  obtain ⟨r, hr, hredEdges⟩ := spanningCycle ((parity_criterion A rung R (fun _ _ => Iff.rfl)).mpr hred) hred_degree x
  obtain ⟨b, hb, hblueEdges⟩ := spanningCycle ((parity_criterion B (fun v => !rung v) U (fun _ _ => Iff.rfl)).mpr hblue) hblue_degree x
  let rHom := Hom.ofLE hRP
  let bHom := Hom.ofLE hUP
  have hrid (v : V × Fin 2) : rHom v = v := rfl
  have hbid (v : V × Fin 2) : bHom v = v := rfl
  refine ⟨x, x, r.map rHom, b.map bHom, hr.map (f := rHom) Function.bijective_id,
    hb.map (f := bHom) Function.bijective_id, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
      rw [Walk.edges_map, Walk.edges_map]
      have hR : Sym2.map rHom = id := by
        ext e
        induction e using Sym2.ind with
        | _ a b => simp [hrid]
      have hU : Sym2.map bHom = id := by
        ext e
        induction e using Sym2.ind with
        | _ a b => simp [hbid]
      rw [hR, hU, List.map_id, List.map_id, hredEdges, hblueEdges]
      have h := hpartition u v
      exact ⟨fun hru hub => h.2 ⟨hru, hub⟩, fun hnu => (h.1.mpr he).resolve_right hnu⟩

/- Explicit checks for the six graphs in B. McKay's nonham38m4.pc, in file order:
https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html
Use vertices 0,...,37. In t, bit u*(u+1)/2+v for v ≤ u records adjacency. In a and b, byte u+38*i
records the position of vertex (u,i) in a cyclic order of length 76, least significant
byte first. All tables are checked by reduction in the kernel. The existence and
exhaustiveness of the classification are not assumed in the sixGraphs lemma. -/
private theorem orderedCycle {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (e : W ≃ Fin 76)
    (hedge : ∀ u v, (cycleGraph 76).Adj (e u) (e v) → G.Adj u v) :
    ∃ (x : W) (w : G.Walk x x), w.IsHamiltonianCycle ∧
      ∀ u v, s(u,v) ∈ w.edges ↔ (cycleGraph 76).Adj (e u) (e v) := by
  have deg : ∀ v, ((cycleGraph 76).neighborSet v).ncard = 2 := by
    intro v
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,card_neighborSet_eq_degree,
      cycleGraph_degree_three_le]
  obtain ⟨p,hp,he⟩ := spanningCycle (G:=cycleGraph 76) cycleGraph_connected deg 0
  let f : cycleGraph 76 →g G := {
    toFun := e.symm
    map_rel' := by
      intro u v h
      apply hedge
      simpa using h }
  have fb : Function.Bijective f := e.symm.bijective
  refine ⟨f 0,p.map f,hp.map fb,?_⟩
  intro u v
  have eq : s(u,v) = Sym2.map f s(e u,e v) := by
    change s(u,v) = s(e.symm (e u),e.symm (e v))
    simp
  rw [Walk.edges_map,eq,List.mem_map_of_injective (Sym2.map.injective fb.1),he]

private theorem twoOrders {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (a b : W ≃ Fin 76)
    (h : ∀ x y, (G.Adj x y ↔
        (cycleGraph 76).Adj (a x) (a y) ∨ (cycleGraph 76).Adj (b x) (b y)) ∧
      ¬ ((cycleGraph 76).Adj (a x) (a y) ∧ (cycleGraph 76).Adj (b x) (b y))) :
    HasHamiltonDecomposition G := by
  obtain ⟨x,p,hp,ep⟩ := orderedCycle G a (fun u v e => (h u v).1.mpr (.inl e))
  obtain ⟨y,q,hq,eq⟩ := orderedCycle G b (fun u v e => (h u v).1.mpr (.inr e))
  refine ⟨x,y,p,q,hp,hq,?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [ep,eq]
    exact ⟨fun hu hv => (h u v).2 ⟨hu,hv⟩,fun hv => ((h u v).1.mp he).resolve_right hv⟩

private theorem verifyOrders (G : SimpleGraph (Fin 38)) (e : Fin 38 ≃ Fin 38)
    (t a b : ℕ) (ht : ∀ u v, G.Adj u v ↔ t / 2^((max (e u).val (e v).val)*(max (e u).val (e v).val+1)/2 + min (e u).val (e v).val) % 2 = 1)
    (cert : let pos := fun (t : ℕ) (x : Fin 38 × Fin 2) =>
      (⟨(t / 2^(8*(x.1.val + 38*x.2.val)) % 256) % 76, Nat.mod_lt _ (by decide)⟩ : Fin 76)
    let edge := fun (t : ℕ) (x y : Fin 38 × Fin 2) =>
      pos t x - pos t y = 1 ∨ pos t y - pos t x = 1
    ∀ (u : Fin 38) (i : Fin 2) (v : Fin 38) (j : Fin 2),
      let x := (u,i)
      let y := (v,j)
      (pos a x = pos a y → x = y) ∧ (pos b x = pos b y → x = y) ∧
      ((i = j ∧ t / 2^((max u.val v.val)*(max u.val v.val+1)/2 + min u.val v.val) % 2 = 1 ∨ u = v ∧ i ≠ j) ↔
        edge a x y ∨ edge b x y) ∧ ¬ (edge a x y ∧ edge b x y)) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  let pos := fun (t : ℕ) (x : Fin 38 × Fin 2) =>
      (⟨(t / 2^(8*(x.1.val + 38*x.2.val)) % 256) % 76, Nat.mod_lt _ (by decide)⟩ : Fin 76)
  let f := Equiv.prodCongr e (Equiv.refl (Fin 2))
  have ha : Function.Bijective (pos a) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp⟩
    rintro ⟨u,i⟩ ⟨v,j⟩
    exact (cert u i v j).1
  have hb : Function.Bijective (pos b) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp⟩
    rintro ⟨u,i⟩ ⟨v,j⟩
    exact (cert u i v j).2.1
  apply twoOrders _ (f.trans (Equiv.ofBijective _ ha)) (f.trans (Equiv.ofBijective _ hb))
  rintro ⟨u,i⟩ ⟨v,j⟩
  have h : (G □ (⊤ : SimpleGraph (Fin 2))).Adj (u,i) (v,j) ↔
      (i = j ∧ t / 2^((max (e u).val (e v).val)*(max (e u).val (e v).val+1)/2 + min (e u).val (e v).val) % 2 = 1 ∨ e u = e v ∧ i ≠ j) := by
    simp only [boxProd_adj,top_adj,ht,e.injective.eq_iff]
    tauto
  rw [h]
  exact (cert (e u) i (e v) j).2.2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8000 in
theorem sixGraphs (G : SimpleGraph (Fin 38)) (e : Fin 38 ≃ Fin 38)
    (t : ℕ) (ht : ∀ u v, G.Adj u v ↔ t / 2^((max (e u).val (e v).val)*(max (e u).val (e v).val+1)/2 + min (e u).val (e v).val) % 2 = 1)
    (h : t ∈ [0xe000000000c0000000030000000018000000030000000840000000200000044000000080000004000001200000020000008000002000001800000800009000004000060001400008000100008004400880020110110020180c481084a,
      0xe000000000c0000000030000000018000000030000000880000000400000048000000100000004000000200000010000024000001000004800000c000010000240000200006000080003000040004001802201100100208804481284a,
      0xe000000000c000000003000000001800000003000000088000000040000004400000008000000400000020000014000000800000200000100000180000300000c0000600000800010000800440044008800200101100201848083084a,
      0xe000000000c0000000030000000018000000030000000880000000400000048000000100000004000000200000010000024000001000004800000c000010000240000200002400008008400020044008802200100100201848083084a,
      0x3800000002600000001100000000100000000300000000800000042000000020000008800000020000001000000098000040800000200040200000200004800202001010010100002008100008001800200081080080300804081084a,
      0xb000000002400000000300000000300000000300000008800000002000000020000008800000020000001000000098000040800000200040200000200004800202001010010100002008100008001800200081080080300804081084a]) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · apply verifyOrders G e _
      0x2627253a282d2435343b292c213c19203d3e1846453f474443424807060d0f49080c0e4a094b382f3739302e233633312a2b22321a1f1c1b171e1d4016040341151405021012130b01110a00
      0x2a27222b162625232c170d0c242d0e0b300f060a310507343e044544353f034849363902373829282119151f201b1a18141e1c2e131d2f101209321108333d3c464342403b474a413a014b00
      ht
    dsimp only
    intro u
    fin_cases u <;> decide +kernel
  · apply verifyOrders G e _
      0x272d262a2c1d1e25242b1c1f21173b3e20163a383f15394014050d0c410304494844024a454b282e31291a2f303223191b3322183c3d3408093735070a3613060e0b4212110f474301104600
      0x2b2c1c2a172d1d21292616202827151438333213390d3e12460c0b3f4547030a4044430241421a191b24182e1e2223252f1f3635303b3734313c3a0e3d110f05060710480409084a49014b00
      ht
    dsimp only
    intro u
    fin_cases u <;> decide +kernel
  · apply verifyOrders G e _
      0x2c2b2d132a180b2e1012190a2f111c30251d3105242034464704213536383a3b4137393e403f15160d1429170c0e0f281a0908271b07261e3206231f3345480322434449023c424a013d4b00
      0x2a24272b3425262d2c353331303a323d3b0d0b3c0e0c0a0946450f130847441012054a11044b2923283722201f2e3836211e2f391d3e1a1c3f191b4015161718411407484342020649010300
      ht
    dsimp only
    intro u
    fin_cases u <;> decide +kernel
  · apply verifyOrders G e _
      0x261e2723211f280f0e2220290b19162e0a18172f0907063534333208050345443e0402413f40251d11241c1312100d1b142a0c1a152d2b3a39302c3b38364847313c374946433d4a01424b00
      0x1a192c1b1827262d1c1f152e1d1e14132f34390a1235380940480b0f0841490c0e054a0d044b2a292b21172825232220162431323b3c30333a3d1136373e3f47461007424445020643010300
      ht
    dsimp only
    intro u
    fin_cases u <;> decide +kernel
  · apply verifyOrders G e _
      0x2b3f3e2c2a4037362d30410945333142440a06070815202232430b05031421230c04024a0d4b3b393d3c293a38352e2f2817463426271e18191112161f47251d1b1a101348241c0f01490e00
      0x3f0735343a3e063638393b11053744450e20212414100f042f481d1c25152c2e4919162d181740080933413d0b0a32423c120c3143460d1f222313292a0330471e1b26282b024a1a27014b00
      ht
    dsimp only
    intro u
    fin_cases u <;> decide +kernel
  · apply verifyOrders G e _
      0x163938171a3c3d3718191b443e36111e3f26474645090a0c101f274803080b0d2849022b292a153a3133143b303234131c432f35121d402524050642412e0f20222304072d0e214a012c4b00
      0x1b1c140f1a1d150e24211e3a0525201f2d393835483b2c04262e4342344929272f334a28324b111213101917160d23221846060c0a0907453736473c2b030b0844413f3d2a0230403e013100
      ht
    dsimp only
    intro u
    fin_cases u <;> decide +kernel

def H1 : Prop := ∀ (m : ℕ), 20 ≤ m →
  ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
    (¬ ∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle) →
    G.IsBipartite →
    let passes := fun (A : Fin 2 → SimpleGraph (Fin (2*m))) (rung : (Fin (2*m)) → Bool) =>
      ∃ (o : (Fin (2*m))) (q : ∀ v, (A 0 ⊔ A 1).Walk v o),
        ∀ d : (Fin (2*m)) → ZMod 2, d ≠ 0 → (∀ v, rung v = true → d v = 0) →
          (∀ u v, (A 0).Adj u v → (A 1).Adj u v → d u = d v) →
          ∃ z : Sym2 (Fin (2*m)) → ZMod 2,
            (∀ u v, (A 0).Adj u v → z s(u,v) = 0) ∧
            (∀ u v, (A 1).Adj u v → z s(u,v) = d u + d v) ∧
            ∃ u v, (A 0 ⊔ A 1).Adj u v ∧
              ((q u).edges.map z).sum ≠ z s(u,v) + ((q v).edges.map z).sum
    ∃ (A : Fin 2 → SimpleGraph (Fin (2*m))) (rung : (Fin (2*m)) → Bool),
      (∀ i, A i ≤ G) ∧
      (∀ i v, ((A i).neighborSet v).ncard = if rung v then 1 else 2) ∧
      passes A rung ∧ passes (fun i => G \ A i) (fun v => !rung v)

def H2 : Prop := ∀ (m : ℕ), 20 ≤ m →
  ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
    (¬ ∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle) →
    ¬ G.IsBipartite →
    let passes := fun (A : Fin 2 → SimpleGraph (Fin (2*m))) (rung : (Fin (2*m)) → Bool) =>
      ∃ (o : (Fin (2*m))) (q : ∀ v, (A 0 ⊔ A 1).Walk v o),
        ∀ d : (Fin (2*m)) → ZMod 2, d ≠ 0 → (∀ v, rung v = true → d v = 0) →
          (∀ u v, (A 0).Adj u v → (A 1).Adj u v → d u = d v) →
          ∃ z : Sym2 (Fin (2*m)) → ZMod 2,
            (∀ u v, (A 0).Adj u v → z s(u,v) = 0) ∧
            (∀ u v, (A 1).Adj u v → z s(u,v) = d u + d v) ∧
            ∃ u v, (A 0 ⊔ A 1).Adj u v ∧
              ((q u).edges.map z).sum ≠ z s(u,v) + ((q v).edges.map z).sum
    ∃ (A : Fin 2 → SimpleGraph (Fin (2*m))) (rung : (Fin (2*m)) → Bool),
      (∀ i, A i ≤ G) ∧
      (∀ i v, ((A i).neighborSet v).ncard = if rung v then 1 else 2) ∧
      passes A rung ∧ passes (fun i => G \ A i) (fun v => !rung v)

/-- Remaining classification of the non-Hamiltonian graphs of order 38. -/
def H3 : Prop := ∀ (G : SimpleGraph (Fin 38)) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
    (¬ ∃ (x : Fin 38) (c : G.Walk x x), c.IsHamiltonianCycle) →
    ∃ (e : Fin 38 ≃ Fin 38) (t : ℕ),
      t ∈ [0xe000000000c0000000030000000018000000030000000840000000200000044000000080000004000001200000020000008000002000001800000800009000004000060001400008000100008004400880020110110020180c481084a,
      0xe000000000c0000000030000000018000000030000000880000000400000048000000100000004000000200000010000024000001000004800000c000010000240000200006000080003000040004001802201100100208804481284a,
      0xe000000000c000000003000000001800000003000000088000000040000004400000008000000400000020000014000000800000200000100000180000300000c0000600000800010000800440044008800200101100201848083084a,
      0xe000000000c0000000030000000018000000030000000880000000400000048000000100000004000000200000010000024000001000004800000c000010000240000200002400008008400020044008802200100100201848083084a,
      0x3800000002600000001100000000100000000300000000800000042000000020000008800000020000001000000098000040800000200040200000200004800202001010010100002008100008001800200081080080300804081084a,
      0xb000000002400000000300000000300000000300000008800000002000000020000008800000020000001000000098000040800000200040200000200004800202001010010100002008100008001800200081080080300804081084a] ∧
      ∀ u v, G.Adj u v ↔ t / 2^((max (e u).val (e v).val)*(max (e u).val (e v).val+1)/2 + min (e u).val (e v).val) % 2 = 1

theorem main : H1 → H2 → H3 → OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2.H3 := by
  intro h1 h2 h3 m hm G _ hcon hreg hpl nh
  by_cases small : m = 19
  · subst m
    obtain ⟨e,t,mem,ht⟩ := h3 G hcon hreg hpl nh
    exact sixGraphs G e t ht mem
  have h20 : 20 ≤ m := by omega
  have : Nonempty (Fin (2*m)) := ⟨⟨0,by omega⟩⟩
  apply decompose hreg
  by_cases h : G.IsBipartite
  · exact h1 m h20 G hcon hreg hpl nh h
  · exact h2 m h20 G hcon hreg hpl nh h

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H3_R1

