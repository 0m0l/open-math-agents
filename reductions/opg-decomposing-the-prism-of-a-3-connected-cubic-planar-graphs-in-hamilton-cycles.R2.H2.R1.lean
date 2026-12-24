import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2

-- Reduction opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R2.H2.R1 of step opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R2.H2
-- Credit: @zepedroc

/-!
# A reduction to two-page chord diagrams

The certificate uses two edge colorings of the base graph and a set of red rungs.
Each color's layer components must meet a rung of that color. Connectivity is then
tested on the base vertices with rungs of that color, joining endpoints when they
can reach each other within a layer.
-/

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

/-- Two chords, presented with their lower endpoints first, interleave. -/
private def Interleave {n : ℕ} (p : Fin n → Fin n) (i j : Fin n) : Prop :=
  (i < j ∧ j < p i ∧ p i < p j) ∨ (j < i ∧ i < p j ∧ p j < p i)

/-- Interleaving chords are assigned to opposite pages. -/
private def TwoPages {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∃ page : Fin n → Bool, (∀ v, page (p v) = page v) ∧
    ∀ i j, Interleave p i j → page i ≠ page j

/-- The boundary cycle and its perfect matching of chords. -/
private def diagram {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    (hne : ∀ v, p v ≠ v) : SimpleGraph (Fin n) :=
  cycleGraph n ⊔
    { Adj := fun u v => p u = v
      symm := ⟨by intro u v h; rw [← h, hp u]⟩
      loopless := ⟨hne⟩ }

/-- Chords join vertices of opposite parity in the bipartite case. -/
private def OppositeParity {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ v, v.val % 2 ≠ (p v).val % 2

variable {V : Type}

/-- Contract layer paths to edges between distinct vertices carrying rungs. -/
private def endpointGraph (A : Fin 2 → SimpleGraph V) (rung : V → Bool) :
    SimpleGraph {v : V // rung v = true} where
  Adj x y := x ≠ y ∧ ∃ i, (A i).Reachable x.val y.val
  symm := ⟨by
    rintro x y ⟨hne, i, h⟩
    exact ⟨hne.symm, i, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each layer component meets a rung, and the contracted graph is preconnected. -/
private structure LayerConnectivity (A : Fin 2 → SimpleGraph V) (rung : V → Bool) : Prop where
  reachesRung : ∀ i v, ∃ w, rung w = true ∧ (A i).Reachable v w
  endpoints : (endpointGraph A rung).Preconnected

/-- Red edges in each layer and red rungs determine the blue edges and rungs. -/
private def HasCertificate (G : SimpleGraph V) : Prop :=
  ∃ (A : Fin 2 → SimpleGraph V) (rung : V → Bool),
    (∀ i, A i ≤ G) ∧
    (∀ i v, ((A i).neighborSet v).ncard = if rung v then 1 else 2) ∧
    LayerConnectivity A rung ∧
    LayerConnectivity (fun i => G \ A i) (fun v => !rung v)

/-- Put the given horizontal edges and rungs in one color class. -/
private def liftColor (A : Fin 2 → SimpleGraph V) (rung : V → Bool) :
    SimpleGraph (V × Fin 2) where
  Adj x y :=
    (x.2 = y.2 ∧ (A x.2).Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ rung x.1 = true)
  symm := ⟨by
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨rfl, h⟩ | ⟨rfl, hne, h⟩)
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr ⟨rfl, hne.symm, h⟩⟩
  loopless := ⟨by simp⟩

private def layerHom (A : Fin 2 → SimpleGraph V) (rung : V → Bool) (i : Fin 2) :
    A i →g liftColor A rung where
  toFun v := (v, i)
  map_rel' h := Or.inl ⟨rfl, h⟩

private theorem rung_reachable {A : Fin 2 → SimpleGraph V} {rung : V → Bool}
    {v : V} (hv : rung v = true) (i j : Fin 2) :
    (liftColor A rung).Reachable (v, i) (v, j) := by
  by_cases h : i = j
  · subst j
    exact Reachable.rfl
  · exact Adj.reachable (Or.inr ⟨rfl, h, hv⟩ : (liftColor A rung).Adj (v, i) (v, j))

private theorem endpoint_reachable {A : Fin 2 → SimpleGraph V} {rung : V → Bool}
    {u v : {w : V // rung w = true}} (p : (endpointGraph A rung).Walk u v) :
    (liftColor A rung).Reachable (u.val, 0) (v.val, 0) := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c h p ih =>
      obtain ⟨_, i, hi⟩ := h
      exact (rung_reachable a.property 0 i).trans
        ((hi.map (layerHom A rung i)).trans ((rung_reachable b.property i 0).trans ih))

private theorem LayerConnectivity.connected_lift [Nonempty V]
    {A : Fin 2 → SimpleGraph V} {rung : V → Bool} (h : LayerConnectivity A rung) :
    (liftColor A rung).Connected := by
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨u, i⟩ ⟨v, j⟩
  obtain ⟨u', hu', hu⟩ := h.reachesRung i u
  obtain ⟨v', hv', hv⟩ := h.reachesRung j v
  obtain ⟨p⟩ := h.endpoints ⟨u', hu'⟩ ⟨v', hv'⟩
  exact (hu.map (layerHom A rung i)).trans ((rung_reachable hu' i 0).trans
    ((endpoint_reachable p).trans ((rung_reachable hv' 0 j).trans
      (hv.map (layerHom A rung j)).symm)))

private theorem ncard_lift_neighbors [Finite V]
    (A : Fin 2 → SimpleGraph V) (rung : V → Bool) (v : V) (i : Fin 2) :
    ((liftColor A rung).neighborSet (v, i)).ncard =
      ((A i).neighborSet v).ncard + if rung v then 1 else 0 := by
  let horizontal := (fun w : V => (w, i)) '' (A i).neighborSet v
  let vertical := (fun j : Fin 2 => (v, j)) '' {j | i ≠ j ∧ rung v = true}
  have hsplit : (liftColor A rung).neighborSet (v, i) = horizontal ∪ vertical := by
    ext w
    rcases w with ⟨w, j⟩
    simp only [mem_neighborSet, liftColor, Set.mem_union, horizontal, vertical,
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
private theorem HasCertificate.decompose [Nonempty V] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (h : HasCertificate G) : HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨A, rung, hle, hdegree, hred, hblue⟩ := h
  let B : Fin 2 → SimpleGraph V := fun i => G \ A i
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
    rw [ncard_lift_neighbors, hdegree]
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
    rw [ncard_lift_neighbors]
    cases hr : rung v
    · have hA : ((A i).neighborSet v).ncard = 2 := by simpa [hr] using hdegree i v
      have hB : ((B i).neighborSet v).ncard = 1 := by omega
      simp [hB]
    · have hA : ((A i).neighborSet v).ncard = 1 := by simpa [hr] using hdegree i v
      have hB : ((B i).neighborSet v).ncard = 2 := by omega
      simp [hB]
  let x : V × Fin 2 := (Classical.choice ‹Nonempty V›, 0)
  obtain ⟨r, hr, hredEdges⟩ := spanningCycle hred.connected_lift hred_degree x
  obtain ⟨b, hb, hblueEdges⟩ := spanningCycle hblue.connected_lift hblue_degree x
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

private theorem decompose_of_iso [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (f : H ≃g G)
    (h : HasHamiltonDecomposition (H □ (⊤ : SimpleGraph (Fin 2)))) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  let g : (H □ (⊤ : SimpleGraph (Fin 2))) ≃g (G □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodCongr f.toEquiv (Equiv.refl (Fin 2))
      map_rel_iff' := by intro a b; simp [boxProd_adj, f.map_rel_iff] }
  obtain ⟨x, y, a, b, ha, hb, hpart⟩ := h
  refine ⟨g x, g y, a.map g.toHom, b.map g.toHom,
    ha.map g.toEquiv.bijective, hb.map g.toEquiv.bijective, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
      have hinj := Sym2.map.injective g.injective
      have he' : s(g.symm u, g.symm v) ∈ (H □ (⊤ : SimpleGraph (Fin 2))).edgeSet := by
        exact g.symm.map_rel_iff.mpr he
      have e_eq : s(u, v) = Sym2.map g s(g.symm u, g.symm v) := by simp
      rw [Walk.edges_map, Walk.edges_map, e_eq]
      change Sym2.map g s(g.symm u, g.symm v) ∈ a.edges.map (Sym2.map g) ↔
        Sym2.map g s(g.symm u, g.symm v) ∉ b.edges.map (Sym2.map g)
      simpa only [List.mem_map_of_injective hinj] using hpart _ he'

private theorem Iso.regular [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : H ≃g G)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) : H.IsRegularOfDegree d := by
  intro v
  have hdeg : H.degree v = G.degree (f v) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.toEquiv.subtypeEquiv (fun _ => f.map_rel_iff.symm))
  rw [hdeg, hreg (f v)]

private theorem Iso.kVertexConnected [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    (f : H ≃g G) {k : ℕ} (hconn : IsKVertexConnected G k) : IsKVertexConnected H k := by
  refine ⟨hconn.1, ?_⟩
  intro X hx
  let Y := X.map f.toEquiv.toEmbedding
  have hY : Y.card < k := by simpa [Y] using hx
  let f' : H.induce ((X : Set V)ᶜ) ≃g G.induce ((Y : Set V)ᶜ) :=
    { toEquiv := f.toEquiv.subtypeEquiv (fun v => by simp [Y])
      map_rel_iff' := by intro a b; exact f.map_rel_iff }
  exact f'.connected_iff.mpr (hconn.2 Y hY)

private theorem ncard_cycle_neighbors {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).neighborSet v).ncard = 2 := by
  match n with
  | 0 | 1 | 2 => omega
  | n + 3 =>
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree,
      cycleGraph_degree_three_le]

/-- In a cubic Hamiltonian graph the edges off the Hamilton cycle form a perfect matching. -/
private theorem exists_diagram {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {x : Fin n} {c : G.Walk x x} (hc : c.IsHamiltonianCycle) :
    ∃ (p : Fin n → Fin n) (hp : Function.Involutive p) (hne : ∀ v, p v ≠ v),
      (∀ v, ¬ (cycleGraph n).Adj v (p v)) ∧ Nonempty (diagram p hp hne ≃g G) := by
  classical
  obtain ⟨copy⟩ := (cycleGraph_isContained_iff (by omega : 2 < n)).mpr
    ⟨x, c, hc.isCycle, by simpa using hc.length_eq⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective copy.toHom copy.injective.bijective_of_finite
  let K := G.comap e
  let Kiso : K ≃g G := ⟨e, Iff.rfl⟩
  have hC : cycleGraph n ≤ K := fun _ _ h => copy.toHom.map_adj h
  let M := K \ cycleGraph n
  have hmatching (v : Fin n) : ∃ w, ∀ u, M.Adj v u ↔ u = w := by
    have hsub : (cycleGraph n).neighborSet v ⊆ K.neighborSet v := fun _ h => hC h
    have hsum : (M.neighborSet v).ncard + ((cycleGraph n).neighborSet v).ncard = 3 := by
      change ((K \ cycleGraph n).neighborSet v).ncard + _ = 3
      rw [neighborSet_sdiff, Set.ncard_sdiff_add_ncard_of_subset hsub,
        Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
      exact Iso.regular Kiso hreg v
    have hncard := ncard_cycle_neighbors hn v
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (show (M.neighborSet v).ncard = 1 by omega)
    exact ⟨w, fun u => by change u ∈ M.neighborSet v ↔ u = w; simp [hw]⟩
  choose p hp using hmatching
  have hMp (v : Fin n) : M.Adj v (p v) := (hp v (p v)).mpr rfl
  have hne (v : Fin n) : p v ≠ v := (hMp v).ne.symm
  have hinv : Function.Involutive p := fun v => ((hp (p v) v).mp (hMp v).symm).symm
  have hD : diagram p hinv hne = K := by
    ext u v
    change (cycleGraph n).Adj u v ∨ p u = v ↔ K.Adj u v
    rw [eq_comm (a := p u), ← hp, show M.Adj u v ↔ K.Adj u v ∧ ¬ (cycleGraph n).Adj u v from
      sdiff_adj _ _ _ _]
    have hsub : (cycleGraph n).Adj u v → K.Adj u v := fun h => hC h
    tauto
  refine ⟨p, hinv, hne, fun v => (hMp v).2, ?_⟩
  rw [hD]
  exact ⟨Kiso⟩

/-- A plane drawing of a chord diagram puts interleaving chords on opposite sides. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (hne : ∀ v, p v ≠ v),
    3 ≤ n → (∀ v, ¬ (cycleGraph n).Adj v (p v)) →
    Nonempty (diagram p hp hne ≃g G) → IsPlanar G → TwoPages p

/-- The opposite-parity chord case. -/
def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (p : Fin (2 * m) → Fin (2 * m)) (hp : Function.Involutive p) (hne : ∀ v, p v ≠ v),
      (∀ v, ¬ (cycleGraph (2 * m)).Adj v (p v)) → TwoPages p →
      IsKVertexConnected (diagram p hp hne) 3 → OppositeParity p →
      HasCertificate (diagram p hp hne)

/-- The case with a chord between vertices of equal parity. -/
def H3 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (p : Fin (2 * m) → Fin (2 * m)) (hp : Function.Involutive p) (hne : ∀ v, p v ≠ v),
      (∀ v, ¬ (cycleGraph (2 * m)).Adj v (p v)) → TwoPages p →
      IsKVertexConnected (diagram p hp hne) 3 → ¬ OppositeParity p →
      HasCertificate (diagram p hp hne)

theorem main : H1 → H2 → H3 →
    OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2.H2 := by
  classical
  intro h1 h2 h3 m hm G _ hconn hreg hplan hham
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, c, hc⟩ := hham
  obtain ⟨p, hp, hne, hchord, ⟨f⟩⟩ := exists_diagram (by omega) G hreg hc
  have hpages := h1 (2 * m) G p hp hne (by omega) hchord ⟨f⟩ hplan
  have hconnected := Iso.kVertexConnected f hconn
  have hcert : HasCertificate (diagram p hp hne) := by
    by_cases hparity : OppositeParity p
    · exact h2 m hm p hp hne hchord hpages hconnected hparity
    · exact h3 m hm p hp hne hchord hpages hconnected hparity
  exact decompose_of_iso f (hcert.decompose (Iso.regular f hreg))

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1
