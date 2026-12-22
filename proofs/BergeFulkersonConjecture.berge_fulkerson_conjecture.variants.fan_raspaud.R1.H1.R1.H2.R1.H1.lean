import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1

-- Credit: @MBimrose, @shtorin, @LordMike
/-!
In the short alternating path case of @MBimrose (#293995), replace the middle
edge of a matching on the cycles by the two end edges of the path. Plesník's
theorem then avoids both end edges. This proves the short path hypothesis
of the reduction, part of the oddness-two argument for Fan–Raspaud.

The cycle coordinates, the matching construction and the assembly of the
triple adapt @shtorin's joined case (#165526). The parity choice below
handles both even cycles and odd cycles minus the base vertex. The switch
uses the other neighbor on the middle cycle when the initial matching misses
the prescribed edge. The degree and Plesník lemmas are from @shtorin (#118897)
under the oddness split of @LordMike. For the general oddness-two result
see E. Máčajová and M. Škoviera, Sparsely intersecting perfect matchings
in cubic graphs, Combinatorica 34 (2014), 61–94.
-/

open SimpleGraph
open OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

namespace FanRaspaudShortPath

variable {V : Type}

/-- Every vertex of a cycle sits at a position below its length. -/
private lemma cycle_index {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle) {v : V}
    (hv : v ∈ p.support) : ∃ i, i < p.length ∧ p.getVert i = v := by
  obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rcases Nat.lt_or_ge n p.length with h | h
  · exact ⟨n, h, hn⟩
  · refine ⟨0, by have := hp.three_le_length; omega, ?_⟩
    have : n = p.length := by omega
    rw [Walk.getVert_zero, ← hn, this, Walk.getVert_length]

/-- A map on positions of a cycle descends to a map on its vertices. -/
private lemma cycle_partner_of_index {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle)
    (D : ℕ → Prop) (j : ℕ → ℕ) (hD : ∀ i, D i → i < p.length) :
    ∃ g : V → V, ∀ i, D i → g (p.getVert i) = p.getVert (j i) := by
  classical
  refine ⟨fun v => if h : ∃ i, D i ∧ p.getVert i = v then p.getVert (j (Nat.find h)) else v,
    fun i hi => ?_⟩
  have h : ∃ k, D k ∧ p.getVert k = p.getVert i := ⟨i, hi, rfl⟩
  have hk : Nat.find h = i := by
    have hs := Nat.find_spec h
    have h1 := hD _ hs.1
    have h2 := hD i hi
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hs.2
  simp only [dif_pos h, hk]

/-- Pair consecutive positions, starting at one exactly when the cycle is odd. -/
private theorem cycle_pairs {F : SimpleGraph V} {r : V} {p : F.Walk r r} (hp : p.IsCycle) :
    ∃ g : V → V, ∀ z ∈ p.support, (Odd p.length → z ≠ r) →
      g z ∈ p.support ∧ (Odd p.length → g z ≠ r) ∧ g (g z) = z ∧ F.Adj z (g z) := by
  let D (i : ℕ) := p.length % 2 ≤ i ∧ i < p.length
  let j (i : ℕ) := if i % 2 = p.length % 2 then i + 1 else i - 1
  obtain ⟨g, hg⟩ := cycle_partner_of_index hp D j (fun _ h => h.2)
  have hj : ∀ i, D i → D (j i) ∧ j (j i) = i := by
    intro i hi
    simp only [D, j] at hi ⊢
    split_ifs <;> omega
  have hadj : ∀ i, D i → F.Adj (p.getVert i) (p.getVert (j i)) := by
    intro i hi
    unfold j
    split
    · exact p.adj_getVert_succ hi.2
    · have hpos : 1 ≤ i := by unfold D at hi; omega
      have h := p.adj_getVert_succ (i := i - 1) (by have := hi.2; omega)
      rw [Nat.sub_add_cancel hpos] at h
      exact h.symm
  refine ⟨g, fun z hz he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := cycle_index hp hz
  have hD : D i := by
    refine ⟨?_, hi⟩
    by_contra! h
    have h0 : i = 0 := by omega
    exact he (Nat.odd_iff.mpr (by omega)) (by rw [h0, Walk.getVert_zero])
  rw [hg i hD]
  obtain ⟨hDj, hji⟩ := hj i hD
  refine ⟨p.getVert_mem_support _, ?_, by rw [hg _ hDj, hji], hadj i hD⟩
  intro ho hr
  have eq : p.getVert (j i) = p.getVert 0 := hr.trans (Walk.getVert_zero p).symm
  have hzero := hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := hDj.2; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) eq
  have := Nat.odd_iff.mp ho
  unfold D at hDj
  omega

private def Away (x y z : V) := z ≠ x ∧ z ≠ y

/-- The 2-factor admits a matching leaving just the two chosen endpoints exposed. -/
private theorem matching_except [Fintype V] {F : SimpleGraph V} {x y : V}
    (hcyc : F.IsCycles) (hnb : ∀ z, (F.neighborSet z).Nonempty)
    (h2 : {c : F.ConnectedComponent | Odd c.supp.ncard}.ncard = 2)
    (hox : Odd (F.connectedComponentMk x).supp.ncard)
    (hoy : Odd (F.connectedComponentMk y).supp.ncard)
    (hne : F.connectedComponentMk x ≠ F.connectedComponentMk y) :
    ∃ g : V → V, ∀ z, Away x y z → Away x y (g z) ∧ g (g z) = z ∧ F.Adj z (g z) := by
  classical
  set cx := F.connectedComponentMk x
  set cy := F.connectedComponentMk y
  have hodd_only : ∀ c : F.ConnectedComponent, Odd c.supp.ncard → c = cx ∨ c = cy := by
    intro c hc
    by_contra h
    push Not at h
    have hsub : ({cx, cy, c} : Set F.ConnectedComponent) ⊆
        {c : F.ConnectedComponent | Odd c.supp.ncard} := by
      intro d hd
      rcases hd with rfl | rfl | rfl
      · exact hox
      · exact hoy
      · exact hc
    have h3 : ({cx, cy, c} : Set F.ConnectedComponent).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨cx, cy, c, hne, h.1.symm, h.2.symm, rfl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hmem : ∀ v, v ∈ (F.connectedComponentMk v).supp :=
    fun v => (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have misses : ∀ (c : F.ConnectedComponent) w, c ≠ F.connectedComponentMk w →
      ∀ z ∈ c.supp, z ≠ w := by
    rintro c w h z hz rfl
    exact h ((ConnectedComponent.mem_supp_iff _ _).mp hz).symm
  have base : ∀ c : F.ConnectedComponent, ∃ r ∈ c.supp, ∀ z ∈ c.supp,
      (Odd c.supp.ncard → z ≠ r) ↔ Away x y z := by
    intro c
    by_cases hx : c = cx
    · subst c
      refine ⟨x, hmem x, fun z hz => ?_⟩
      have h : Odd cx.supp.ncard := hox
      simp [Away, h, misses cx y hne z hz]
    by_cases hy : c = cy
    · subst c
      refine ⟨y, hmem y, fun z hz => ?_⟩
      have h : Odd cy.supp.ncard := hoy
      simp [Away, h, misses cy x hne.symm z hz]
    obtain ⟨r, hr⟩ := c.nonempty_supp
    have he : ¬ Odd c.supp.ncard := fun h => (hodd_only c h).elim hx hy
    exact ⟨r, hr, fun z hz => iff_of_true (fun h => (he h).elim)
      ⟨misses c x hx z hz, misses c y hy z hz⟩⟩
  have part : ∀ c : F.ConnectedComponent, ∃ g : V → V, ∀ z ∈ c.supp, Away x y z →
      g z ∈ c.supp ∧ Away x y (g z) ∧ g (g z) = z ∧ F.Adj z (g z) := by
    intro c
    obtain ⟨r, hr, hrz⟩ := base c
    obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hr (hnb r)
    have hlen : p.length = c.supp.ncard := by rw [← IsCycle_ncard_verts hp, hverts]
    have hsupp : ∀ z, z ∈ p.support ↔ z ∈ c.supp := by
      intro z
      rw [← Walk.mem_verts_toSubgraph, hverts]
    obtain ⟨g, hg⟩ := cycle_pairs hp
    simp only [hlen, hsupp] at hg
    refine ⟨g, fun z hz ha => ?_⟩
    obtain ⟨hc, h, hi, hadj⟩ := hg z hz ((hrz z hz).mpr ha)
    exact ⟨hc, (hrz _ hc).mp h, hi, hadj⟩
  choose g hg using part
  refine ⟨fun z => g (F.connectedComponentMk z) z, fun z ha => ?_⟩
  obtain ⟨hc, h, hi, hadj⟩ := hg _ z (hmem z) ha
  refine ⟨h, ?_, hadj⟩
  dsimp only
  rw [(ConnectedComponent.mem_supp_iff _ _).mp hc, hi]

/-- In the even component carrying the middle edge, interchange the two
alternating matchings if needed. All other components are unchanged. -/
private theorem use_middle {F : SimpleGraph V} {x y u v : V}
    (hcyc : F.IsCycles) (huv : F.Adj u v)
    (hux : F.connectedComponentMk u ≠ F.connectedComponentMk x)
    (huy : F.connectedComponentMk u ≠ F.connectedComponentMk y)
    (g : V → V) (hg : ∀ z, Away x y z → Away x y (g z) ∧ g (g z) = z ∧ F.Adj z (g z)) :
    ∃ f : V → V, f u = v ∧ ∀ z, Away x y z →
      Away x y (f z) ∧ f (f z) = z ∧ F.Adj z (f z) := by
  classical
  by_cases h : g u = v
  · exact ⟨g, h, hg⟩
  let c := F.connectedComponentMk u
  have away : ∀ z ∈ c.supp, Away x y z := by
    intro z hz
    have he : F.connectedComponentMk z = c := (ConnectedComponent.mem_supp_iff _ _).mp hz
    exact ⟨fun h => hux (he.symm.trans (congrArg F.connectedComponentMk h)),
      fun h => huy (he.symm.trans (congrArg F.connectedComponentMk h))⟩
  have alt : ∀ z ∈ c.supp, ∃ w, g z ≠ w ∧ F.Adj z w :=
    fun z hz => hcyc.other_adj_of_adj (hg z (away z hz)).2.2
  let f (z : V) := if hz : z ∈ c.supp then Classical.choose (alt z hz) else g z
  have hf : ∀ z ∈ c.supp, g z ≠ f z ∧ F.Adj z (f z) := by
    intro z hz
    simp only [f, dif_pos hz]
    exact Classical.choose_spec (alt z hz)
  have unique : ∀ z ∈ c.supp, ∀ w, g z ≠ w → F.Adj z w → f z = w :=
    fun z hz w hne hadj =>
      (hcyc.existsUnique_ne_adj (hg z (away z hz)).2.2).unique (hf z hz) ⟨hne, hadj⟩
  refine ⟨f, unique u ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) _ h huv, ?_⟩
  intro z hz
  by_cases ht : z ∈ c.supp
  · obtain ⟨hne, hadj⟩ := hf z ht
    have hft := (c.mem_supp_congr_adj hadj).mp ht
    refine ⟨away _ hft, unique (f z) hft _ ?_ hadj.symm, hadj⟩
    intro he
    apply hne
    exact (congrArg g he).symm.trans (hg _ (away _ hft)).2.1
  · obtain ⟨h1, h2, h3⟩ := hg z hz
    have hgt : g z ∉ c.supp := fun h => ht ((c.mem_supp_congr_adj h3).mpr h)
    simpa only [f, dif_neg ht, dif_neg hgt] using
      (show Away x y (g z) ∧ g (g z) = z ∧ F.Adj z (g z) from ⟨h1, h2, h3⟩)

/-- A short alternating walk starts with a matching edge. After it there
is either at most one cycle edge or exactly a cycle edge and a matching edge. -/
private theorem short_edges {G : SimpleGraph V} {N : G.Subgraph} {x y : V}
    (Q : G.Walk x y) (hxy : x ≠ y)
    (halt : ∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val))
    (hlen : Q.length ≤ 3) :
    ∃ u, N.Adj x u ∧ ((G.deleteEdges N.edgeSet).connectedComponentMk u =
        (G.deleteEdges N.edgeSet).connectedComponentMk y ∨
      ∃ v, (G.deleteEdges N.edgeSet).Adj u v ∧ N.Adj v y) := by
  cases Q with
  | nil => exact (hxy rfl).elim
  | cons hxu q =>
    rename_i u
    refine ⟨u, Subgraph.mem_edgeSet.mp ((halt ⟨0, by simp⟩).mpr (by exact ⟨0, rfl⟩)), ?_⟩
    cases q with
    | nil => exact Or.inl rfl
    | cons huv p =>
      rename_i v
      have hf : (G.deleteEdges N.edgeSet).Adj u v := by
        refine deleteEdges_adj.mpr ⟨huv, ?_⟩
        intro h
        have hodd : Even (1 : ℕ) := (halt ⟨1, by simp⟩).mp h
        exact (by decide : ¬ Even (1 : ℕ)) hodd
      cases p with
      | nil => exact Or.inl (ConnectedComponent.connectedComponentMk_eq_of_adj hf)
      | cons hvw r =>
        cases r with
        | nil =>
          exact Or.inr ⟨v, hf, Subgraph.mem_edgeSet.mp ((halt ⟨2, by simp⟩).mpr ⟨1, rfl⟩)⟩
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega

/-- Remove the middle pair, match the four special vertices along the
path, and choose the third perfect matching to avoid both end edges. -/
private theorem switch [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : BergeFulkersonConjecture.IsCubic G) (hbr : G.IsBridgeless)
    {N : G.Subgraph} (hN : N.IsPerfectMatching) {x y u v : V}
    (hxu : N.Adj x u) (hvy : N.Adj v y) (hu : Away x y u)
    (g : V → V) (hgu : g u = v)
    (hg : ∀ z, Away x y z → Away x y (g z) ∧ g (g z) = z ∧
      (G.deleteEdges N.edgeSet).Adj z (g z)) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  classical
  let D : Finset V := {x, y, u, v}
  let E : Finset (Sym2 V) := {s(x, u), s(v, y)}
  have hn := Subgraph.isPerfectMatching_iff.mp hN
  choose p hp using fun z => (hn z).exists
  have hspecial : ∀ z ∈ D, p z ∈ D ∧ s(z, p z) ∈ E := by
    intro z hz
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [(hn _).unique (hp _) hxu]; simp [D, E]
    · rw [(hn _).unique (hp _) hvy.symm, Sym2.eq_swap]; simp [D, E]
    · rw [(hn _).unique (hp _) hxu.symm, Sym2.eq_swap]; simp [D, E]
    · rw [(hn _).unique (hp _) hvy]; simp [D, E]
  have hgv : g v = u := by rw [← hgu]; exact (hg _ hu).2.1
  let f (z : V) := if z ∈ D then p z else g z
  have hf : ∀ z, f (f z) = z ∧ G.Adj z (f z) ∧ (s(z, f z) ∈ N.edgeSet → s(z, f z) ∈ E) := by
    intro z
    by_cases hz : z ∈ D
    · obtain ⟨hpz, he⟩ := hspecial z hz
      simp only [f, if_pos hz, if_pos hpz]
      exact ⟨(hn _).unique (hp _) (hp z).symm, N.adj_sub (hp z), fun _ => he⟩
    · have ha : Away x y z := by
        exact ⟨fun he => hz (by simp [D, he]), fun he => hz (by simp [D, he])⟩
      obtain ⟨⟨h1, h2⟩, hi, hadj⟩ := hg z ha
      have hgz : g z ∉ D := by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rintro (h | h | h | h)
        · exact h1 h
        · exact h2 h
        · rw [h, hgu] at hi
          exact hz (.inr (.inr (.inr hi.symm)))
        · rw [h, hgv] at hi
          exact hz (.inr (.inr (.inl hi.symm)))
      simp only [f, if_neg hz, if_neg hgz]
      exact ⟨hi, (deleteEdges_adj.mp hadj).1, fun he => ((deleteEdges_adj.mp hadj).2 he).elim⟩
  let M₁ : G.Subgraph :=
    { verts := Set.univ
      Adj := fun a b => b = f a
      adj_sub := fun h => h ▸ (hf _).2.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun a b h => by rw [h, (hf a).1]⟩ }
  have hM₁ : M₁.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro z
    exact ⟨f z, rfl, fun _ h => h⟩
  have hE : E.card ≤ 2 := by
    exact (Finset.card_insert_le s(x, u) {s(v, y)}).trans (by simp)
  obtain ⟨M₂, hM₂, havoid⟩ := plesnik hcub hbr E hE
  refine ⟨![N, M₁, M₂], fun i => by fin_cases i <;> simpa, fun e he => ?_⟩
  obtain ⟨h0, h1, h2⟩ := he
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  induction e using Sym2.ind with
  | _ a b =>
    have hb : b = f a := Subgraph.mem_edgeSet.mp h1
    subst b
    exact havoid _ ((hf a).2.2 h0) h2

private theorem result : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ hcub hbr N hN h2 hno x y Q hxy _hpath hox hoy hne halt hlen
  classical
  obtain ⟨u, hxu, htail⟩ := short_edges (N := N) Q hxy halt hlen
  set F := G.deleteEdges N.edgeSet with hF
  have huy : F.connectedComponentMk u ≠ F.connectedComponentMk y := by
    intro he
    have ho : Odd (F.connectedComponentMk u).supp.ncard := by rw [he]; exact hoy
    exact hno ⟨x, u, hxu, hox, ho, fun h => hne (h.trans he)⟩
  obtain ⟨v, huv, hvy⟩ := htail.resolve_left huy
  have huv' := ConnectedComponent.connectedComponentMk_eq_of_adj huv
  have hux : F.connectedComponentMk u ≠ F.connectedComponentMk x := by
    intro he
    have he' : F.connectedComponentMk v = F.connectedComponentMk x := huv'.symm.trans he
    have ho : Odd (F.connectedComponentMk v).supp.ncard := by rw [he']; exact hox
    exact hno ⟨v, y, hvy, ho, hoy, fun h => hne (he'.symm.trans h)⟩
  have hdeg : ∀ z, F.degree z = 2 := degree_deleteEdges_eq_two hcub hN
  have hcyc : F.IsCycles := by
    intro z _
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree, hdeg]
  have hnb : ∀ z, (F.neighborSet z).Nonempty := by
    intro z
    obtain ⟨w, hw⟩ : (F.neighborFinset z).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree, hdeg]
      decide
    exact ⟨w, (mem_neighborFinset _ _ _).mp hw⟩
  obtain ⟨g, hg⟩ := matching_except hcyc hnb h2 hox hoy hne
  obtain ⟨f, hfu, hf⟩ := use_middle hcyc huv hux huy g hg
  have hu : Away x y u :=
    ⟨fun h => hux (congrArg F.connectedComponentMk h), fun h => huy (congrArg F.connectedComponentMk h)⟩
  exact switch hcub hbr hN hxu hvy hu f hfu hf

end FanRaspaudShortPath

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1.H1 :=
  FanRaspaudShortPath.result
