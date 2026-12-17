import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2

-- Reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R2.H2.R1 of step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R2.H2
-- Credit: @Wineondili

/-!
A finite 3-free digraph has a maximal 3-free extension on the same vertices.
Every nonedge of that extension is a diagonal of an induced directed square, and
a feedback set restricts to a subgraph with at least as many ordered nonedges.
Reversing a vertex ordering settles the case with at most as many arcs as
unordered nonedges. The dense cases split along the two-clique and circular interval theorems of
Chudnovsky, Seymour and Sullivan, Cycles in dense digraphs, 3.1 and 5.1.
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

theorem short_free_iff {V : Type} (G : Digraph V) :
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) ↔
      (∀ x, ¬ G.Adj x x) ∧
      (∀ x y, G.Adj x y → ¬ G.Adj y x) ∧
      (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) := by
  constructor
  · intro h
    have hloop (x : V) : ¬ G.Adj x x := by
      intro e
      exact h 1 (fun _ => x) (by decide)
        ⟨by decide, fun _ _ _ => Subsingleton.elim _ _, fun _ => e⟩
    have htwo (x y : V) (e : G.Adj x y) (f : G.Adj y x) : False := by
      have hxy : x ≠ y := fun h => hloop y (h ▸ e)
      apply h 2 ![x, y] (by decide)
      refine ⟨by decide, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hxy hij).elim | exact (hxy hij.symm).elim
      · intro i
        fin_cases i <;> first | exact e | exact f
    refine ⟨hloop, htwo, ?_⟩
    intro x y z e f g
    have hxy : x ≠ y := fun h => hloop y (h ▸ e)
    have hyz : y ≠ z := fun h => hloop z (h ▸ f)
    have hzx : z ≠ x := fun h => hloop x (h ▸ g)
    apply h 3 ![x, y, z] (by decide)
    refine ⟨by decide, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hxy hij).elim | exact (hxy hij.symm).elim
        | exact (hyz hij).elim | exact (hyz hij.symm).elim
        | exact (hzx hij).elim | exact (hzx hij.symm).elim
    · intro i
      fin_cases i <;> first | exact e | exact f | exact g
  · rintro ⟨hloop, htwo, hthree⟩ m c hm ⟨hpos, _, edges⟩
    interval_cases m
    · exact hloop _ (edges 0)
    · exact htwo _ _ (edges 0) (edges 1)
    · exact hthree _ _ _ (edges 0) (edges 1) (edges 2)

theorem two_step_of_maximal {V : Type} {G : Digraph V}
    (hmax : Maximal (fun K : Digraph V =>
      ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle K c) G)
    {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) (hvu : ¬ G.Adj v u) :
    ∃ z, G.Adj u z ∧ G.Adj z v := by
  by_contra h
  have hnopath (z : V) (e : G.Adj u z) (f : G.Adj z v) : False := h ⟨z, e, f⟩
  obtain ⟨hloop, htwo, hthree⟩ := (short_free_iff G).1 hmax.1
  let K : Digraph V := ⟨fun x y => G.Adj x y ∨ x = v ∧ y = u⟩
  have hle : G ≤ K := fun _ _ e => Or.inl e
  have hfree : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle K c := by
    apply (short_free_iff K).2
    dsimp [K]
    exact ⟨by grind, by grind, by grind⟩
  have hr : K ≤ G := hmax.2 hfree hle
  exact hvu (hr (show K.Adj v u from Or.inr ⟨rfl, rfl⟩))

theorem maximal_iff_two_step {V : Type} {G : Digraph V}
    (hfree : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    Maximal (fun K : Digraph V =>
      ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle K c) G ↔
      ∀ u v, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u → ∃ z, G.Adj u z ∧ G.Adj z v := by
  constructor
  · exact fun hm _ _ => two_step_of_maximal hm
  · intro hw
    refine ⟨hfree, ?_⟩
    intro K hk hle u v e
    obtain ⟨hloop, htwo, hthree⟩ := (short_free_iff K).1 hk
    by_contra hf
    have hne : u ≠ v := fun h => hloop v (h ▸ e)
    have hb : ¬ G.Adj v u := fun f => htwo _ _ e (hle f)
    obtain ⟨z, hvz, hzu⟩ := hw v u hne.symm hb hf
    exact hthree _ _ _ e (hle hvz) (hle hzu)

theorem square_of_maximal {V : Type} {G : Digraph V}
    (hmax : Maximal (fun K : Digraph V =>
      ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle K c) G)
    {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) (hvu : ¬ G.Adj v u) :
    ∃ z t, G.Adj u z ∧ G.Adj z v ∧ G.Adj v t ∧ G.Adj t u ∧
      z ≠ t ∧ ¬ G.Adj z t ∧ ¬ G.Adj t z := by
  have hw := (maximal_iff_two_step hmax.1).1 hmax
  obtain ⟨z, huz, hzv⟩ := hw u v hne huv hvu
  obtain ⟨t, hvt, htu⟩ := hw v u hne.symm hvu huv
  obtain ⟨_, htwo, hthree⟩ := (short_free_iff G).1 hmax.1
  exact ⟨z, t, huz, hzv, hvt, htu, fun h => htwo _ _ hvt (h ▸ hzv),
    fun e => hthree _ _ _ huz e htu, fun e => hthree _ _ _ hvt e hzv⟩

theorem cycle_mono {V : Type} {G K : Digraph V} (h : G ≤ K) {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) : IsDirectedCycle K c :=
  ⟨hc.1, hc.2.1, fun i => h (hc.2.2 i)⟩

theorem nonedges_antitone {V : Type} [Fintype V] [DecidableEq V]
    {G K : Digraph V} [DecidableRel G.Adj] [DecidableRel K.Adj] (h : G ≤ K) :
    orderedNonEdges K ≤ orderedNonEdges G := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hu, hne, hf, hb⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hu, hne, fun e => hf (h e), fun e => hb (h e)⟩

theorem restrict_feedback {V : Type} [Fintype V] [DecidableEq V]
    {G K : Digraph V} [DecidableRel G.Adj] [DecidableRel K.Adj] (h : G ≤ K)
    (F : Finset (V × V)) (hc : ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs K F) c)
    (hb : 4 * F.card ≤ orderedNonEdges K) :
    ∃ E : Finset (V × V), (∀ p ∈ E, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G E) c) ∧
      4 * E.card ≤ orderedNonEdges G := by
  let E := F.filter (fun p => G.Adj p.1 p.2)
  have hdel : deleteArcs G E ≤ deleteArcs K F := by
    intro u v edge
    exact ⟨h edge.1, fun hm => edge.2 (Finset.mem_filter.mpr ⟨hm, edge.1⟩)⟩
  refine ⟨E, fun _ hp => (Finset.mem_filter.mp hp).2, fun m c hcyc =>
    hc m c (cycle_mono hdel hcyc), ?_⟩
  exact (Nat.mul_le_mul_left 4 (Finset.card_filter_le _ _)).trans (hb.trans (nonedges_antitone h))

theorem acyclic_of_rank {V α : Type} [LinearOrder α] {G : Digraph V} (r : V → α)
    (hr : ∀ x y, G.Adj x y → r x < r y) (m : ℕ) (c : Fin m → V) :
    ¬ IsDirectedCycle G c := by
  rintro ⟨hpos, _, hedges⟩
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => r (c j)) hn
  exact (not_lt_of_ge (hi (finRotate m i) (Finset.mem_univ _))) (hr _ _ (hedges i))

theorem feedback_of_rank {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (r : V → ℕ)
    (hb : 4 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).card ≤
      orderedNonEdges G) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  let F := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)
  refine ⟨F, fun _ hp => (Finset.mem_filter.mp hp).2.1, acyclic_of_rank r ?_, hb⟩
  intro x y e
  apply lt_of_not_ge
  exact fun h => e.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, h⟩)

theorem sparse_feedback {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x)
    (hs : 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card ≤ orderedNonEdges G) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G := by
  classical
  let r := Fintype.equivFin V
  let A := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  let B := A.filter (fun p => r p.2 ≤ r p.1)
  let C := A.filter (fun p => ¬ r p.2 ≤ r p.1)
  have ha : B.card + C.card = A.card := A.card_filter_add_card_filter_not _
  change 2 * A.card ≤ orderedNonEdges G at hs
  have memA (x y : V) (e : G.Adj x y) : (x, y) ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩
  by_cases h : B.card ≤ C.card
  · refine ⟨B, fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
      acyclic_of_rank r ?_, by omega⟩
    intro x y e
    exact lt_of_not_ge (fun hn => e.2 (Finset.mem_filter.mpr ⟨memA x y e.1, hn⟩))
  · refine ⟨C, fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
      acyclic_of_rank (fun x => OrderDual.toDual (r x)) ?_, by omega⟩
    intro x y e
    change r y < r x
    have hle : r y ≤ r x := by
      by_contra hn
      exact e.2 (Finset.mem_filter.mpr ⟨memA x y e.1, hn⟩)
    apply lt_of_le_of_ne hle
    intro he
    have hyx : y = x := r.injective he
    exact hloop x (hyx ▸ e.1)

/-- On two cliques, the deleted arcs can all cross between the two colors. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u →
      ∃ z t, G.Adj u z ∧ G.Adj z v ∧ G.Adj v t ∧ G.Adj t u ∧
        z ≠ t ∧ ¬ G.Adj z t ∧ ¬ G.Adj t z) →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∀ color : ((G.toSimpleGraphInclusive)ᶜ).Coloring (Fin 2),
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2 ∧ color p.1 ≠ color p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

/-- With an odd closed walk of nonedges, a circular interval order gives a
second class covered by a sharp bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u →
      ∃ z t, G.Adj u z ∧ G.Adj z v ∧ G.Adj v t ∧ G.Adj t u ∧
        z ≠ t ∧ ¬ G.Adj z t ∧ ¬ G.Adj t z) →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∀ (x : V) (w : ((G.toSimpleGraphInclusive)ᶜ).Walk x x), Odd w.length →
    ∀ order : V ≃ Fin (Fintype.card V),
    (∀ u v w, @sbtw _ (LT.toSBtw _) (order u) (order v) (order w) →
      G.Adj u w → G.Adj u v ∧ G.Adj v w) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

/-- The remaining ordering problem has both an odd closed walk of nonedges
and an obstructing triple for every proposed circular interval order. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u →
      ∃ z t, G.Adj u z ∧ G.Adj z v ∧ G.Adj v t ∧ G.Adj t u ∧
        z ≠ t ∧ ¬ G.Adj z t ∧ ¬ G.Adj t z) →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∀ (x : V) (w : ((G.toSimpleGraphInclusive)ᶜ).Walk x x), Odd w.length →
    (∀ order : V ≃ Fin (Fintype.card V), ∃ u v w,
      @sbtw _ (LT.toSBtw _) (order u) (order v) (order w) ∧
      G.Adj u w ∧ ¬ (G.Adj u v ∧ G.Adj v w)) →
    ∃ r : V → ℕ,
      4 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).card ≤
        orderedNonEdges G

theorem main : H1 → H2 → H3 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2.H2 := by
  intro hcliques hcircular hremaining V _ _ G _ hshort hcyclic
  classical
  obtain ⟨K, hGK, hmax⟩ := Finite.exists_le_maximal
    (p := fun D : Digraph V => ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle D c) hshort
  have hkc : ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle K c := by
    obtain ⟨m, c, hc⟩ := hcyclic
    exact ⟨m, c, cycle_mono hGK hc⟩
  have hw (u v : V) (hne : u ≠ v) (hf : ¬ K.Adj u v) (hb : ¬ K.Adj v u) :
      ∃ z t, K.Adj u z ∧ K.Adj z v ∧ K.Adj v t ∧ K.Adj t u ∧
        z ≠ t ∧ ¬ K.Adj z t ∧ ¬ K.Adj t z := square_of_maximal hmax hne hf hb
  suffices hk : ∃ F : Finset (V × V), (∀ p ∈ F, K.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs K F) c) ∧
      4 * F.card ≤ orderedNonEdges K by
    obtain ⟨F, _, hc, hb⟩ := hk
    exact restrict_feedback hGK F hc hb
  by_cases hd : orderedNonEdges K <
      2 * (Finset.univ.filter (fun p : V × V => K.Adj p.1 p.2)).card
  · by_cases hcol : ((K.toSimpleGraphInclusive)ᶜ).Colorable 2
    · obtain ⟨color⟩ := hcol
      obtain ⟨F, hF, hc, hb⟩ := hcliques V K hmax.1 hkc hw hd color
      exact ⟨F, fun p hp => (hF p hp).1, hc, hb⟩
    · rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hcol
      push Not at hcol
      obtain ⟨x, w, hwodd⟩ := hcol
      have ho := Nat.not_even_iff_odd.mp hwodd
      let between (order : V ≃ Fin (Fintype.card V)) (u v z : V) :=
        @sbtw _ (LT.toSBtw _) (order u) (order v) (order z)
      by_cases hcirc : ∃ order : V ≃ Fin (Fintype.card V), ∀ u v z,
          between order u v z → K.Adj u z → K.Adj u v ∧ K.Adj v z
      · obtain ⟨order, hi⟩ := hcirc
        exact hcircular V K hmax.1 hkc hw hd x w ho order hi
      · have hob (order : V ≃ Fin (Fintype.card V)) : ∃ u v z,
            between order u v z ∧ K.Adj u z ∧ ¬ (K.Adj u v ∧ K.Adj v z) := by
          by_contra h
          apply hcirc
          refine ⟨order, ?_⟩
          intro u v z hbet he
          by_contra hm
          exact h ⟨u, v, z, hbet, he, hm⟩
        obtain ⟨r, hr⟩ := hremaining V K hmax.1 hkc hw hd x w ho hob
        exact feedback_of_rank K r hr
  · exact sparse_feedback K ((short_free_iff K).1 hmax.1).1 (le_of_not_gt hd)

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1
