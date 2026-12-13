import OMAStatements.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

/-!
# Canonical reduction of the Alspach-Rosenfeld conjecture to Hamiltonian and large non-Hamiltonian polyhedra

-- Credit: @devallibus

This reduction establishes the Handshaking parity (`|V| = 2m`, `m ≥ 2`) and full graph-isomorphism
invariance of 3-vertex-connectivity, 3-regularity, planarity, and prism Hamilton-decomposability,
transporting the Alspach-Rosenfeld conjecture from arbitrary finite types `V` to canonical vertex
sets `Fin (2 * m)` and splitting it into three mathematically independent sub-theorems:

- `H1` (Holton-McKay, 1988): every 3-connected cubic planar graph on `2m < 38` vertices (`2 ≤ m < 19`)
  is Hamiltonian.
- `H2`: every Hamiltonian 3-connected cubic planar graph on `2m` vertices (`2 ≤ m`) has a
  Hamilton-decomposable prism `G □ K₂`.
- `H3`: every non-Hamiltonian 3-connected cubic planar graph on `2m ≥ 38` vertices (`19 ≤ m`) has a
  Hamilton-decomposable prism `G □ K₂`.
-/

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

private lemma card_even_of_cubic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsKVertexConnected G 3) (hreg : G.IsRegularOfDegree 3) :
    ∃ m : ℕ, 2 ≤ m ∧ Fintype.card V = 2 * m := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hreg_sum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  have hlt : 3 < Fintype.card V := hconn.1
  refine ⟨G.edgeFinset.card - Fintype.card V, ?_, ?_⟩ <;> omega

private lemma iso_isKVertexConnected {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {k : ℕ}
    (hconn : IsKVertexConnected H k) : IsKVertexConnected G k := by
  refine ⟨?_, ?_⟩
  · simpa [Fintype.card_congr f.toEquiv] using hconn.1
  · intro X hX
    let Y : Finset W := X.map f.toEquiv.toEmbedding
    have hYcard : Y.card < k := by simpa [Y] using hX
    have hYconn : (H.induce ((Y : Set W)ᶜ)).Connected := hconn.2 Y hYcard
    have hmem_iff : ∀ v : V, v ∈ ((X : Set V)ᶜ) ↔ f v ∈ ((Y : Set W)ᶜ) := by
      intro v
      simp [Y]
    have hmem_symm : ∀ w : W, w ∈ ((Y : Set W)ᶜ) ↔ f.symm w ∈ ((X : Set V)ᶜ) := by
      intro w
      simpa using (hmem_iff (f.symm w)).symm
    have : Nonempty ↥((X : Set V)ᶜ) := by
      obtain ⟨⟨w, hw⟩⟩ := hYconn.nonempty
      exact ⟨⟨f.symm w, (hmem_symm w).mp hw⟩⟩
    refine SimpleGraph.Connected.mk ?_
    intro u v
    have hreach : (H.induce ((Y : Set W)ᶜ)).Reachable
        ⟨f u.1, (hmem_iff u.1).mp u.2⟩ ⟨f v.1, (hmem_iff v.1).mp v.2⟩ :=
      hYconn.preconnected _ _
    obtain ⟨p⟩ := hreach
    let φ : (H.induce ((Y : Set W)ᶜ)) →g (G.induce ((X : Set V)ᶜ)) :=
      { toFun := fun w => ⟨f.symm w.1, (hmem_symm w.1).mp w.2⟩
        map_rel' := by
          intro a b hab
          change G.Adj (f.symm a.1) (f.symm b.1)
          exact f.symm.map_rel_iff.mpr hab }
    have hp := p.map φ
    have hu : φ ⟨f u.1, (hmem_iff u.1).mp u.2⟩ = u := by
      ext
      simp [φ]
    have hv : φ ⟨f v.1, (hmem_iff v.1).mp v.2⟩ = v := by
      ext
      simp [φ]
    exact ⟨hp.copy hu hv⟩

private lemma iso_isRegularOfDegree {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) {d : ℕ} (hreg : H.IsRegularOfDegree d) : G.IsRegularOfDegree d := by
  intro v
  have hdeg : G.degree v = H.degree (f v) := by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    exact Finset.card_bij (fun x _ => f x)
      (fun x hx => by
        rw [SimpleGraph.mem_neighborFinset] at hx ⊢
        exact f.map_rel_iff.mpr hx)
      (fun x₁ _ x₂ _ h => f.injective h)
      (fun y hy => by
        rw [SimpleGraph.mem_neighborFinset] at hy
        refine ⟨f.symm y, ?_, by simp⟩
        rw [SimpleGraph.mem_neighborFinset]
        simpa using f.symm.map_rel_iff.mpr hy)
  rw [hdeg]
  exact hreg (f v)

private lemma iso_isPlanar {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hplan : IsPlanar H) : IsPlanar G := by
  obtain ⟨pos, arc, hpos, harc_inj, harc_end, harc_vert, harc_disj⟩ := hplan
  let mapE : G.edgeSet → H.edgeSet := fun e =>
    ⟨Sym2.map f e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simpa [SimpleGraph.mem_edgeSet] using f.map_rel_iff.mpr he⟩
  have hmapE_inj : Function.Injective mapE := by
    intro e₁ e₂ h
    apply Subtype.ext
    have h1 : Sym2.map f e₁.1 = Sym2.map f e₂.1 := congrArg Subtype.val h
    exact (Sym2.map.injective f.injective) h1
  refine ⟨pos ∘ f, fun e => arc (mapE e), hpos.comp f.injective, ?_, ?_, ?_, ?_⟩
  · intro e
    exact harc_inj (mapE e)
  · intro e
    simpa [mapE, Sym2.map_map] using harc_end (mapE e)
  · intro e t ht v
    exact harc_vert (mapE e) t ht (f v)
  · intro e₁ e₂ hne s t hs ht
    exact harc_disj (mapE e₁) (mapE e₂) (fun h => hne (hmapE_inj h)) s t hs ht

private lemma iso_isHamiltonianCycle {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {x : V} {c : G.Walk x x}
    (hc : c.IsHamiltonianCycle) : (c.map f.toHom).IsHamiltonianCycle := by
  refine ⟨?_, ?_⟩
  · exact hc.1.map f.injective
  · intro w
    cases c with
    | nil => exact False.elim (hc.1.ne_nil rfl)
    | cons h p =>
      have hcount : p.support.count (f.symm w) = 1 := by
        simpa using hc.2 (f.symm w)
      have h1 : (p.support.map f).count (f (f.symm w)) = p.support.count (f.symm w) :=
        List.count_map_of_injective p.support f f.injective (f.symm w)
      simpa [Walk.support_map, hcount] using h1

private lemma iso_hasHamiltonDecomposition {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hdec : HasHamiltonDecomposition G) : HasHamiltonDecomposition H := by
  obtain ⟨x, y, a, b, ha, hb, hpart⟩ := hdec
  refine ⟨f x, f y, a.map f.toHom, b.map f.toHom,
    iso_isHamiltonianCycle f ha, iso_isHamiltonianCycle f hb, ?_⟩
  intro e he
  let e0 : Sym2 V := Sym2.map f.symm e
  have he0_mem : e0 ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ u v =>
      simpa [e0, SimpleGraph.mem_edgeSet] using f.symm.map_rel_iff.mpr he
  have he_eq : e = Sym2.map f e0 := by
    simp [e0, Sym2.map_map]
  have hmem_a : e ∈ (a.map f.toHom).edges ↔ e0 ∈ a.edges := by
    rw [Walk.edges_map, he_eq]
    exact List.mem_map_of_injective (Sym2.map.injective f.injective)
  have hmem_b : e ∈ (b.map f.toHom).edges ↔ e0 ∈ b.edges := by
    rw [Walk.edges_map, he_eq]
    exact List.mem_map_of_injective (Sym2.map.injective f.injective)
  rw [hmem_a, hmem_b]
  exact hpart e0 he0_mem

def H1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → m < 19 →
    ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
        ∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle

def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
        (∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle) →
          HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

def H3 : Prop :=
  ∀ (m : ℕ), 19 ≤ m →
    ∀ (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G →
        (¬ ∃ (x : Fin (2 * m)) (c : G.Walk x x), c.IsHamiltonianCycle) →
          HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles.main := by
  intro h1 h2 h3 V _ _ G _ hconn hreg hplan
  obtain ⟨m, hm2, hcard⟩ := card_even_of_cubic G hconn hreg
  let e : V ≃ Fin (2 * m) := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin (2 * m)) := G.comap e.symm
  let iso : G' ≃g G := ⟨e.symm, Iff.rfl⟩
  have hconn' : IsKVertexConnected G' 3 := iso_isKVertexConnected iso hconn
  have hreg' : G'.IsRegularOfDegree 3 := iso_isRegularOfDegree iso hreg
  have hplan' : IsPlanar G' := iso_isPlanar iso hplan
  have hdec' : HasHamiltonDecomposition (G' □ (⊤ : SimpleGraph (Fin 2))) := by
    by_cases hlt : m < 19
    · exact h2 m hm2 G' hconn' hreg' hplan' (h1 m hm2 hlt G' hconn' hreg' hplan')
    · by_cases hham : ∃ (x : Fin (2 * m)) (c : G'.Walk x x), c.IsHamiltonianCycle
      · exact h2 m hm2 G' hconn' hreg' hplan' hham
      · exact h3 m (by omega) G' hconn' hreg' hplan' hham
  let prismIso : (G' □ (⊤ : SimpleGraph (Fin 2))) ≃g (G □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodCongr iso.toEquiv (Equiv.refl (Fin 2))
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.boxProd_adj, iso.map_rel_iff] }
  exact iso_hasHamiltonDecomposition prismIso hdec'

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2
