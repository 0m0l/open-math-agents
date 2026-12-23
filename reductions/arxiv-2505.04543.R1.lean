import OMAStatements.S_arxiv_2505_04543

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for proper h-conflict-free colourings (`arxiv-2505.04543`)

We establish reusable graph-colouring infrastructure and unconditionally prove:
1. Distance-2 sufficiency (`dist2Proper_implies_hcf`): any distance-2 proper
   `k`-colouring is a proper `h`-conflict-free `k`-colouring for every `h`.
2. Colour monotonicity (`exists_hcf_mono`): proper `h`-conflict-free
   `k₁`-colourability implies `k₂`-colourability for all `k₁ ≤ k₂`.
3. Greedy distance-2 colouring (`exists_dist2Proper_coloring`): every finite
   graph `G` admits a distance-2 proper colouring with `k` colours whenever
   `G.maxDegree ^ 2 + 1 ≤ k`.
4. Small-order regime (`exists_hcf_of_card_le`): every finite graph `G` with
   `Fintype.card V ≤ h * G.maxDegree + 1` admits a proper `h`-conflict-free
   `(h * G.maxDegree + 1)`-colouring (via an injective colouring).
5. Connected-component reduction (`exists_hcf_of_components`): setting
   `Δ₁ = max Δ₀ (Δ₀ ^ 2)`, any finite graph `G` with `Δ₁ ≤ G.maxDegree`
   decomposes into connected components `C : G.ConnectedComponent` whose
   induced subgraphs `G.induce C.supp` have `G_C.maxDegree ≤ G.maxDegree`;
   components with `G_C.maxDegree < Δ₀` satisfy `G_C.maxDegree ^ 2 + 1 ≤ Δ₀ ^ 2 ≤ G.maxDegree`
   and are coloured greedily at distance 2, while components with `Δ₀ ≤ G_C.maxDegree`
   are handled by small order, simplicial ordering (`H1`), or the open core (`H2`).

This reduces `OMA.S_arxiv_2505_04543.main` cleanly to:
- `H1`: all finite graphs admitting an `h`-bounded simplicial elimination ordering
  (proved unconditionally in `proofs/arxiv-2505.04543.R1.H1.lean`), and
- `H2`: connected graphs of sufficiently large maximum degree `Δ ≥ Δ₀` with
  `h * Δ + 1 < Fintype.card V` and no `h`-bounded simplicial elimination ordering.
-/

namespace OMA.R_arxiv_2505_04543_R1

/-! ### Part 1: Distance-2 sufficiency and colour monotonicity -/

/-- Any distance-2 proper `k`-colouring of a finite graph `G` is a proper
`h`-conflict-free `k`-colouring for every `h : ℕ`. -/
lemma dist2Proper_implies_hcf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (c : G.Coloring (Fin k))
    (hd2 : ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c u ≠ c w) :
    ∀ v : V,
      min h (G.degree v) ≤
        (Finset.univ.filter (fun col : Fin k =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
  intro v
  have hinj : Set.InjOn (fun u : V => c u) (G.neighborFinset v : Set V) := by
    intro u hu w hw hcuw
    by_contra hne
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu hw
    exact hd2 v u w hu hw hne hcuw
  have hsub :
      (G.neighborFinset v).image (fun u => c u) ⊆
        Finset.univ.filter (fun col : Fin k =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1) := by
    intro col hcol
    rcases Finset.mem_image.mp hcol with ⟨u, hu, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfilt : (G.neighborFinset v).filter (fun w => c w = c u) = {u} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hcw⟩
        exact hinj hw hu hcw
      · rintro rfl
        exact ⟨hu, rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hcard :
      G.degree v ≤
        (Finset.univ.filter (fun col : Fin k =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
    calc G.degree v
        = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree (v := v)).symm
      _ = ((G.neighborFinset v).image (fun u => c u)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun col : Fin k =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card :=
            Finset.card_le_card hsub
  exact (Nat.min_le_right h (G.degree v)).trans hcard

/-- Colour monotonicity: a proper `h`-conflict-free `k₁`-colouring embeds into
a proper `h`-conflict-free `k₂`-colouring whenever `k₁ ≤ k₂`. -/
lemma exists_hcf_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hc : ∃ c : G.Coloring (Fin k₁), ∀ v : V,
      min h (G.degree v) ≤
        (Finset.univ.filter (fun col : Fin k₁ =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card) :
    ∃ c : G.Coloring (Fin k₂), ∀ v : V,
      min h (G.degree v) ≤
        (Finset.univ.filter (fun col : Fin k₂ =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
  rcases hc with ⟨c, hc_hcf⟩
  let c' : G.Coloring (Fin k₂) :=
    SimpleGraph.Coloring.mk (fun v => Fin.castLE hle (c v))
      (fun hadj => (Fin.castLE_injective hle).ne (c.valid hadj))
  refine ⟨c', fun v => ?_⟩
  let S₁ : Finset (Fin k₁) :=
    Finset.univ.filter (fun col : Fin k₁ =>
      ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)
  let S₂ : Finset (Fin k₂) :=
    Finset.univ.filter (fun col : Fin k₂ =>
      ((G.neighborFinset v).filter (fun u => c' u = col)).card = 1)
  have hsub : S₁.image (Fin.castLE hle) ⊆ S₂ := by
    intro col hcol
    rcases Finset.mem_image.mp hcol with ⟨col₁, hcol₁, rfl⟩
    have hcard₁ : ((G.neighborFinset v).filter (fun u => c u = col₁)).card = 1 :=
      (Finset.mem_filter.mp hcol₁).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfilt :
        (G.neighborFinset v).filter (fun u => c' u = Fin.castLE hle col₁) =
          (G.neighborFinset v).filter (fun u => c u = col₁) := by
      ext u
      simp only [Finset.mem_filter, c', SimpleGraph.Coloring.mk]
      exact and_congr_right fun _ => (Fin.castLE_injective hle).eq_iff
    rw [hfilt, hcard₁]
  have hle_card : S₁.card ≤ S₂.card := by
    calc S₁.card
        = (S₁.image (Fin.castLE hle)).card :=
            (Finset.card_image_of_injective S₁ (Fin.castLE_injective hle)).symm
      _ ≤ S₂.card := Finset.card_le_card hsub
  exact (hc_hcf v).trans hle_card

/-! ### Part 2: Greedy distance-2 colouring theorem -/

private lemma card_dist2_ball_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    ((G.neighborFinset a).biUnion
      (fun u => insert u ((G.neighborFinset u).erase a))).card ≤ G.maxDegree ^ 2 := by
  have hstep : ∀ u ∈ G.neighborFinset a,
      (insert u ((G.neighborFinset u).erase a)).card ≤ G.maxDegree := by
    intro u hu
    have ha_mem : a ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u a).mpr (G.adj_symm ((G.mem_neighborFinset a u).mp hu))
    have herase : ((G.neighborFinset u).erase a).card = (G.neighborFinset u).card - 1 :=
      Finset.card_erase_of_mem ha_mem
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
    have hle_ins : (insert u ((G.neighborFinset u).erase a)).card ≤
        ((G.neighborFinset u).erase a).card + 1 := Finset.card_insert_le _ _
    have hdeg : (G.neighborFinset u).card ≤ G.maxDegree := by
      rw [G.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree u
    omega
  calc ((G.neighborFinset a).biUnion
          (fun u => insert u ((G.neighborFinset u).erase a))).card
      ≤ ∑ u ∈ G.neighborFinset a, (insert u ((G.neighborFinset u).erase a)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G.neighborFinset a, G.maxDegree := Finset.sum_le_sum hstep
    _ = (G.neighborFinset a).card * G.maxDegree := by simp
    _ = G.degree a * G.maxDegree := by rw [G.card_neighborFinset_eq_degree]
    _ ≤ G.maxDegree * G.maxDegree := Nat.mul_le_mul_right _ (G.degree_le_maxDegree a)
    _ = G.maxDegree ^ 2 := (sq G.maxDegree).symm

/-- Greedy distance-2 colouring theorem: every finite graph `G` admits a distance-2
proper colouring in `Fin k` whenever `G.maxDegree ^ 2 + 1 ≤ k`. -/
lemma exists_dist2Proper_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree ^ 2 + 1 ≤ k) :
    ∃ c : G.Coloring (Fin k),
      ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c u ≠ c w := by
  have hk_pos : 0 < k := by omega
  have hpart : ∀ S : Finset V, ∃ f : V → Fin k,
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) ∧
      (∀ v : V, ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x ≠ y → f x ≠ f y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, hk_pos⟩, fun _ hx => absurd hx (Finset.notMem_empty _),
        fun _ _ hx => absurd hx (Finset.notMem_empty _)⟩
    | @insert a S ha ih =>
      rcases ih with ⟨f, hprop, hd2⟩
      let forbV : Finset V :=
        (G.neighborFinset a).biUnion (fun u => insert u ((G.neighborFinset u).erase a))
      let forbC : Finset (Fin k) := forbV.image f
      have hcard_forb : forbC.card < (Finset.univ : Finset (Fin k)).card := by
        have h1 : forbC.card ≤ forbV.card := Finset.card_image_le
        have h2 : forbV.card ≤ G.maxDegree ^ 2 := card_dist2_ball_le G a
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hne : ((Finset.univ : Finset (Fin k)) \ forbC).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin k)) ⊆ forbC :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hne with ⟨col, hcol⟩
      have hcol_not : col ∉ forbC := (Finset.mem_sdiff.mp hcol).2
      have havoid : ∀ w ∈ forbV, f w ≠ col := fun w hw hfw =>
        hcol_not (Finset.mem_image.mpr ⟨w, hw, hfw⟩)
      let f' : V → Fin k := Function.update f a col
      have hf'_a : f' a = col := Function.update_self a col f
      have hf'_S : ∀ x ∈ S, f' x = f x := fun x hx =>
        Function.update_of_ne (fun (hxa : x = a) => ha (hxa ▸ hx)) col f
      refine ⟨f', ?_, ?_⟩
      · intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd rfl (G.ne_of_adj hadj)
        · rw [hf'_a, hf'_S y hyS]
          have hy_forb : y ∈ forbV := Finset.mem_biUnion.mpr
            ⟨y, (G.mem_neighborFinset _ y).mpr hadj, Finset.mem_insert_self _ _⟩
          exact (havoid y hy_forb).symm
        · rw [hf'_S x hxS, hf'_a]
          have hx_forb : x ∈ forbV := Finset.mem_biUnion.mpr
            ⟨x, (G.mem_neighborFinset _ x).mpr (G.adj_symm hadj), Finset.mem_insert_self _ _⟩
          exact havoid x hx_forb
        · rw [hf'_S x hxS, hf'_S y hyS]
          exact hprop x hxS y hyS hadj
      · intro v x hx y hy hvx hvy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd rfl hxy
        · rw [hf'_a, hf'_S y hyS]
          have hy_forb : y ∈ forbV := Finset.mem_biUnion.mpr
            ⟨v, (G.mem_neighborFinset _ v).mpr (G.adj_symm hvx),
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨hxy.symm, (G.mem_neighborFinset v y).mpr hvy⟩)⟩
          exact (havoid y hy_forb).symm
        · rw [hf'_S x hxS, hf'_a]
          have hx_forb : x ∈ forbV := Finset.mem_biUnion.mpr
            ⟨v, (G.mem_neighborFinset _ v).mpr (G.adj_symm hvy),
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨hxy, (G.mem_neighborFinset v x).mpr hvx⟩)⟩
          exact havoid x hx_forb
        · rw [hf'_S x hxS, hf'_S y hyS]
          exact hd2 v x hxS y hyS hvx hvy hxy
  rcases hpart Finset.univ with ⟨f, hprop, hd2⟩
  refine ⟨SimpleGraph.Coloring.mk f (fun hadj => hprop _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj),
    fun v u w hvu hvw huw => hd2 v u (Finset.mem_univ _) w (Finset.mem_univ _) hvu hvw huw⟩

/-! ### Part 3: Small-order injective colouring theorem -/

/-- Any finite graph `G` with `Fintype.card V ≤ k` admits a distance-2 proper
(and hence proper `h`-conflict-free) colouring in `Fin k`. -/
lemma exists_hcf_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h k : ℕ} (hcard : Fintype.card V ≤ k) :
    ∃ c : G.Coloring (Fin k), ∀ v : V,
      min h (G.degree v) ≤
        (Finset.univ.filter (fun col : Fin k =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hinj : Function.Injective (fun v : V => Fin.castLE hcard (e v)) :=
    (Fin.castLE_injective hcard).comp e.injective
  let c : G.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun v => Fin.castLE hcard (e v))
      (fun hadj => hinj.ne (G.ne_of_adj hadj))
  refine ⟨c, dist2Proper_implies_hcf c ?_⟩
  intro _ u w _ _ huw
  exact hinj.ne huw

/-! ### Part 4: Connected-component decomposition and gluing -/

lemma connected_induce_supp {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have hne : Nonempty C.supp := by
    rcases C.nonempty_supp with ⟨v, hv⟩
    exact ⟨⟨v, hv⟩⟩
  refine { preconnected := fun u w => ?_, nonempty := hne }
  have hreach : G.Reachable u.1 w.1 :=
    SimpleGraph.ConnectedComponent.exact (u.2.trans w.2.symm)
  rcases hreach with ⟨p⟩
  have hlift : ∀ {x y : V} (q : G.Walk x y) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
      (G.induce C.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | @nil z =>
      intro hx _
      exact SimpleGraph.Reachable.refl (G := G.induce C.supp) (⟨z, hx⟩ : C.supp)
    | @cons x z y hadj q ih =>
      intro hx hy
      have hz : z ∈ C.supp := by
        change G.connectedComponentMk z = C
        rw [← hx]
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (show (G.induce C.supp).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hadj))
        (ih hz hy)
  exact hlift p u.2 w.2

lemma degree_induce_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj] (v : C.supp) :
    (G.induce C.supp).degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (u : C.supp) _ => u.1) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwC : w ∈ C.supp := by
      change G.connectedComponentMk w = C
      rw [← v.2]
      exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hw)).symm
    exact ⟨⟨w, hwC⟩, ((G.induce C.supp).mem_neighborFinset v ⟨w, hwC⟩).mpr hw, rfl⟩

lemma maxDegree_induce_supp_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj] :
    (G.induce C.supp).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  rw [degree_induce_supp G C v]
  exact G.degree_le_maxDegree v.1

private lemma exists_hcf_of_components {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h k : ℕ}
    (hcomp : ∀ (C : G.ConnectedComponent) [Fintype C.supp] [DecidableEq C.supp]
      [DecidableRel (G.induce C.supp).Adj],
      ∃ c : (G.induce C.supp).Coloring (Fin k), ∀ v : C.supp,
        min h ((G.induce C.supp).degree v) ≤
          (Finset.univ.filter (fun col : Fin k =>
            (((G.induce C.supp).neighborFinset v).filter (fun u => c u = col)).card = 1)).card) :
    ∃ c : G.Coloring (Fin k), ∀ v : V,
      min h (G.degree v) ≤
        (Finset.univ.filter (fun col : Fin k =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
  let _ : ∀ C : G.ConnectedComponent, DecidablePred (fun v : V => v ∈ C.supp) :=
    fun _ => Classical.decPred _
  have hcomp' : ∀ C : G.ConnectedComponent,
      ∃ c : (G.induce C.supp).Coloring (Fin k), ∀ v : C.supp,
        min h ((G.induce C.supp).degree v) ≤
          (Finset.univ.filter (fun col : Fin k =>
            (((G.induce C.supp).neighborFinset v).filter (fun u => c u = col)).card = 1)).card :=
    fun C => hcomp C
  let cC : ∀ C : G.ConnectedComponent, (G.induce C.supp).Coloring (Fin k) :=
    fun C => Classical.choose (hcomp' C)
  have hcC : ∀ C : G.ConnectedComponent, ∀ v : C.supp,
      min h ((G.induce C.supp).degree v) ≤
        (Finset.univ.filter (fun col : Fin k =>
          (((G.induce C.supp).neighborFinset v).filter (fun u => cC C u = col)).card = 1)).card :=
    fun C => Classical.choose_spec (hcomp' C)
  let cfn : V → Fin k := fun v => cC (G.connectedComponentMk v) ⟨v, rfl⟩
  have hcfn_eq : ∀ (C : G.ConnectedComponent) (v : V) (hv : v ∈ C.supp),
      cfn v = cC C ⟨v, hv⟩ := by
    intro C v hv
    dsimp only [cfn]
    have hC : G.connectedComponentMk v = C := hv
    cases hC
    rfl
  let c : G.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk cfn (by
      intro u v hadj
      let C := G.connectedComponentMk u
      have hv : v ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
      rw [hcfn_eq C u rfl, hcfn_eq C v hv]
      exact (cC C).valid (show (G.induce C.supp).Adj ⟨u, rfl⟩ ⟨v, hv⟩ from hadj))
  refine ⟨c, fun v => ?_⟩
  let C := G.connectedComponentMk v
  let v' : C.supp := ⟨v, rfl⟩
  have hdeg : (G.induce C.supp).degree v' = G.degree v := degree_induce_supp G C v'
  have hfilt_eq :
      Finset.univ.filter (fun col : Fin k =>
        ((G.neighborFinset v).filter (fun u => c u = col)).card = 1) =
      Finset.univ.filter (fun col : Fin k =>
        (((G.induce C.supp).neighborFinset v').filter (fun u => cC C u = col)).card = 1) := by
    ext col
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcard_eq :
        ((G.neighborFinset v).filter (fun u => c u = col)).card =
          (((G.induce C.supp).neighborFinset v').filter (fun u => cC C u = col)).card := by
      refine Finset.card_bij (fun (u : V) hu =>
        ⟨u, (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1))).symm⟩) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huN, hcu⟩
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp huN
        have huC : u ∈ C.supp :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
        refine Finset.mem_filter.mpr ⟨((G.induce C.supp).mem_neighborFinset v' ⟨u, huC⟩).mpr hadj, ?_⟩
        rw [← hcfn_eq C u huC]
        exact hcu
      · intro u₁ _ u₂ _ heq
        exact congrArg Subtype.val heq
      · intro u' hu'
        rcases Finset.mem_filter.mp hu' with ⟨hu'N, hcu'⟩
        have hadj : G.Adj v u'.1 := ((G.induce C.supp).mem_neighborFinset v' u').mp hu'N
        refine ⟨u'.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u'.1).mpr hadj, ?_⟩,
          Subtype.ext rfl⟩
        change cfn u'.1 = col
        rw [hcfn_eq C u'.1 u'.2]
        exact hcu'
    rw [hcard_eq]
  rw [← hdeg, hfilt_eq]
  exact hcC C v'

/-! ### Hypotheses and main reduction -/

def H1 : Prop :=
  ∀ h : ℕ, 0 < h →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
          ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
            G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂)) →
      ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
        min h (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card

def H2 : Prop :=
  ∀ h : ℕ, 0 < h → ∃ Δ₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      G.Connected →
      h * G.maxDegree + 1 < Fintype.card V →
      ¬ (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
          ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
            G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂)) →
      ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
        min h (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_04543.main := by
  intro h1 h2 h hh
  rcases h2 h hh with ⟨Δ₀, hΔ₀⟩
  refine ⟨max Δ₀ (Δ₀ ^ 2), ?_⟩
  intro V _ _ G _ hΔ
  apply exists_hcf_of_components G
  intro C _ _ _
  have hmax_le : (G.induce C.supp).maxDegree ≤ G.maxDegree := maxDegree_induce_supp_le G C
  have hcol_le : h * (G.induce C.supp).maxDegree + 1 ≤ h * G.maxDegree + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left h hmax_le) 1
  by_cases hlt : (G.induce C.supp).maxDegree < Δ₀
  · have hsq_le : (G.induce C.supp).maxDegree ^ 2 + 1 ≤ h * G.maxDegree + 1 := by
      have hΔsq : Δ₀ ^ 2 ≤ G.maxDegree := (le_max_right Δ₀ (Δ₀ ^ 2)).trans hΔ
      have h1_le_h : 1 ≤ h := hh
      have hΔ_le_hΔ : G.maxDegree ≤ h * G.maxDegree := by
        simpa using Nat.mul_le_mul_right G.maxDegree h1_le_h
      have hbound : (G.induce C.supp).maxDegree ^ 2 + 1 ≤ Δ₀ ^ 2 := by
        nlinarith
      omega
    rcases exists_dist2Proper_coloring (G.induce C.supp) hsq_le with ⟨c, hd2⟩
    exact ⟨c, dist2Proper_implies_hcf c hd2⟩
  · have hge : Δ₀ ≤ (G.induce C.supp).maxDegree := Nat.le_of_not_lt hlt
    apply exists_hcf_mono hcol_le
    by_cases hsmall : Fintype.card C.supp ≤ h * (G.induce C.supp).maxDegree + 1
    · exact exists_hcf_of_card_le (G.induce C.supp) hsmall
    · have hbig : h * (G.induce C.supp).maxDegree + 1 < Fintype.card C.supp :=
        Nat.lt_of_not_ge hsmall
      by_cases hsimp :
          ∃ e : Fin (Fintype.card C.supp) ≃ C.supp,
            ∀ i : Fin (Fintype.card C.supp),
              {j : Fin (Fintype.card C.supp) | j < i ∧ (G.induce C.supp).Adj (e j) (e i)}.ncard ≤ h ∧
              ∀ j₁ j₂ : Fin (Fintype.card C.supp), j₁ < i → j₂ < i → j₁ ≠ j₂ →
                (G.induce C.supp).Adj (e j₁) (e i) → (G.induce C.supp).Adj (e j₂) (e i) →
                (G.induce C.supp).Adj (e j₁) (e j₂)
      · exact h1 h hh C.supp (G.induce C.supp) hsimp
      · exact hΔ₀ C.supp (G.induce C.supp) hge (connected_induce_supp G C) hbig hsimp

end OMA.R_arxiv_2505_04543_R1
