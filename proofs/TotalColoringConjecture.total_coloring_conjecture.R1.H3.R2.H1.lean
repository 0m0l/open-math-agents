import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2

/-! Extend a total coloring across a vertex of degree one or two. -/

open SimpleGraph

namespace TotalExtension

lemma unpack {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] (h : G.totalChromaticNumber ≤ n) :
    ∃ (vc : V → Fin n) (ec : Sym2 V → Fin n),
      (∀ x y, G.Adj x y → vc x ≠ vc y) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → ec s(x,y) ≠ ec s(x,z)) ∧
      (∀ x y, G.Adj x y → vc x ≠ ec s(x,y)) := by
  classical
  have hmin : G.TotalColorable G.totalChromaticNumber :=
    Nat.sInf_mem (s := {k | G.TotalColorable k}) ⟨_, G.totalColorable_card_add_card⟩
  obtain ⟨c, hv, he, hi⟩ := hmin
  let f := Fin.castLEEmb h
  let edge (e : Sym2 V) : Fin n := if he : e ∈ G.edgeSet then f (c (.inr ⟨e, he⟩)) else 0
  refine ⟨fun x => f (c (.inl x)), edge, fun x y hxy => f.injective.ne (hv x y hxy), ?_, ?_⟩
  · intro x y z hxy hxz hyz
    have h₁ : s(x,y) ∈ G.edgeSet := hxy
    have h₂ : s(x,z) ∈ G.edgeSet := hxz
    simp only [edge, dif_pos h₁, dif_pos h₂]
    apply f.injective.ne
    apply he _ _ _ ⟨x, Sym2.mem_mk_left x y, Sym2.mem_mk_left x z⟩
    exact fun eq => hyz (Sym2.congr_right.mp (congrArg Subtype.val eq))
  · intro x y hxy
    have h₁ : s(x,y) ∈ G.edgeSet := hxy
    simp only [edge, dif_pos h₁]
    exact f.injective.ne (hi x _ (Sym2.mem_mk_left x y))

lemma pack {V : Type} (G : SimpleGraph V) {n : ℕ} (vc : V → Fin n)
    (ec : V → V → Fin n) (hs : ∀ x y, ec x y = ec y x)
    (hv : ∀ x y, G.Adj x y → vc x ≠ vc y)
    (he : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → ec x y ≠ ec x z)
    (hi : ∀ x y, G.Adj x y → vc x ≠ ec x y) : G.totalChromaticNumber ≤ n := by
  let edge : Sym2 V → Fin n := Sym2.lift ⟨ec, hs⟩
  apply Nat.sInf_le (s := {k | G.TotalColorable k})
  refine ⟨Sum.elim vc (fun e => edge e.val), hv, ?_, ?_⟩
  · rintro ⟨e, h₁⟩ ⟨f, h₂⟩ hef ⟨x, hxe, hxf⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    apply he x y z h₁ h₂
    rintro rfl
    exact hef rfl
  · rintro x ⟨e, h₁⟩ hxe
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact hi x y h₁

/-- Choose distinct colors for the edges at v, respecting the old coloring at each far endpoint. -/
lemma starColors {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (v : V) (hmax : G.maxDegree ≤ D)
    (hpos : 0 < G.degree v) (hsmall : G.degree v ≤ 2)
    (vc : V → Fin (D + 2)) (ec : Sym2 V → Fin (D + 2)) :
    ∃ f : V → Fin (D + 2), (∀ u, G.Adj v u → f u ≠ vc u) ∧
      (∀ u w, G.Adj v u → G.Adj u w → w ≠ v → f u ≠ ec s(u,w)) ∧
      (∀ u w, G.Adj v u → G.Adj v w → u ≠ w → f u ≠ f w) := by
  classical
  let legal (u : V) (c : Fin (D + 2)) : Prop :=
    c ≠ vc u ∧ ∀ w, G.Adj u w → w ≠ v → c ≠ ec s(u,w)
  -- Even after reserving one extra color, at most D + 1 colors are forbidden.
  have pick (u : V) (extra : Fin (D + 2)) (hu : G.Adj v u) :
      ∃ c, legal u c ∧ c ≠ extra := by
    let near := (G.neighborFinset u).erase v
    let used := near.image (fun w => ec s(u,w))
    let banned := insert extra (insert (vc u) used)
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hu.symm
    have hnear : near.card = G.degree u - 1 := Finset.card_erase_of_mem hv
    have hdeg := (G.degree_le_maxDegree u).trans hmax
    have hpos_u := hu.symm.degree_pos_left
    have hused : used.card ≤ near.card := Finset.card_image_le
    have hcard := Finset.card_insert_le (vc u) used
    have hbanned : banned.card ≤ (insert (vc u) used).card + 1 := Finset.card_insert_le _ _
    have hlt : banned.card < (Finset.univ : Finset (Fin (D + 2))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have avoid : c ≠ extra ∧ c ≠ vc u ∧ c ∉ used := by
      simpa [banned, not_or] using hc
    refine ⟨c, ⟨avoid.2.1, ?_⟩, avoid.1⟩
    intro w hw hn heq
    apply avoid.2.2
    rw [heq]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hn, (G.mem_neighborFinset _ _).mpr hw⟩, rfl⟩
  choose f hf using pick
  obtain ⟨a, ha⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
  -- Reserve the first edge color at every remaining neighbor. There is at most one.
  let ca := f a 0 ha
  let col (u : V) := if h : G.Adj v u then (if u = a then ca else f u ca h) else 0
  have hcol (u : V) (hu : G.Adj v u) : legal u (col u) := by
    by_cases he : u = a
    · subst u
      simpa [col, ca, ha] using (hf a 0 ha).1
    · simpa [col, he, hu] using (hf u ca hu).1
  refine ⟨col, fun u hu => (hcol u hu).1, fun u w hu => (hcol u hu).2 w, ?_⟩
  intro u w hu hw huw
  by_cases h₁ : u = a
  · subst u
    simpa [col, huw.symm, ha, hw] using (hf w ca hw).2.symm
  by_cases h₂ : w = a
  · subst w
    simpa [col, huw, ha, hu] using (hf u ca hu).2
  have hthree : 2 < (G.neighborFinset v).card :=
    Finset.two_lt_card_iff.mpr ⟨u, w, a, (G.mem_neighborFinset _ _).mpr hu,
      (G.mem_neighborFinset _ _).mpr hw, (G.mem_neighborFinset _ _).mpr ha, huw, h₁, h₂⟩
  exact False.elim (Nat.not_lt_of_ge hsmall hthree)

/-- The colors on the neighbors and on the incident edges forbid at most four colors at v. -/
lemma vertexColor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (v : V) (hD : 6 ≤ D) (hs : G.degree v ≤ 2)
    (vc f : V → Fin (D + 2)) :
    ∃ a : Fin (D + 2), ∀ u, G.Adj v u → a ≠ vc u ∧ a ≠ f u := by
  classical
  let N := G.neighborFinset v
  let used := N.image vc ∪ N.image f
  have hN : N.card ≤ 2 := hs
  have hcard : used.card ≤ 2 + 2 :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans hN) (Finset.card_image_le.trans hN))
  have hlt : used.card < (Finset.univ : Finset (Fin (D + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun u hu => ?_⟩
  have hu' : u ∈ N := (G.mem_neighborFinset v u).mpr hu
  exact ⟨fun e => ha (e ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem vc hu')),
    fun e => ha (e ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem f hu'))⟩

end TotalExtension

open TotalExtension

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2.H1 := by
  intro V _ _ G _ D v hD hmax hpos hsmall hcolor
  classical
  obtain ⟨vc, ec, oldV, oldE, oldI⟩ := unpack (G.deleteIncidenceSet v) hcolor
  obtain ⟨f, otherVertex, otherEdge, starDistinct⟩ := starColors G D v hmax hpos hsmall vc ec
  obtain ⟨a, fresh⟩ := vertexColor G D v hD hsmall vc f
  let vertex (x : V) := if x = v then a else vc x
  let edge (x y : V) := if x = v then f y else if y = v then f x else ec s(x,y)
  have oldAdj {x y : V} (h : G.Adj x y) (hx : x ≠ v) (hy : y ≠ v) :
      (G.deleteIncidenceSet v).Adj x y := deleteIncidenceSet_adj.mpr ⟨h, hx, hy⟩
  apply pack G vertex edge
  · intro x y
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [edge, hx, hy, Sym2.eq_swap]
  · intro x y hxy
    by_cases hx : x = v
    · subst x
      simpa [vertex, hxy.ne.symm] using (fresh y hxy).1
    · by_cases hy : y = v
      · subst y
        simpa [vertex, hx] using (fresh x hxy.symm).1.symm
      · simpa [vertex, hx, hy] using oldV x y (oldAdj hxy hx hy)
  · intro x y z hxy hxz hyz
    by_cases hx : x = v
    · subst x
      simpa [edge] using starDistinct y z hxy hxz hyz
    · by_cases hy : y = v
      · subst y
        simpa [edge, hx, hyz.symm] using otherEdge x z hxy.symm hxz hyz.symm
      · by_cases hz : z = v
        · subst z
          simpa [edge, hx, hy] using (otherEdge x y hxz.symm hxy hy).symm
        · simpa [edge, hx, hy, hz] using
            oldE x y z (oldAdj hxy hx hy) (oldAdj hxz hx hz) hyz
  · intro x y hxy
    by_cases hx : x = v
    · subst x
      simpa [vertex, edge] using (fresh y hxy).2
    · by_cases hy : y = v
      · subst y
        simpa [vertex, edge, hx] using (otherVertex x hxy.symm).symm
      · simpa [vertex, edge, hx, hy] using oldI x y (oldAdj hxy hx hy)
