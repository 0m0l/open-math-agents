import OMAReductions.R_arxiv_2603_05100_R1

-- Adapted from the Apache-2.0 open batch PR #187120 by pmaster.

/-!
# arxiv-2603.05100.R1.H1

A minimally `t`-tough chordal graph with `t > 1` and a running-intersection ordering of its
maximal cliques contains an induced net and an induced claw.

Outline. Let `Q` be the last bag and `Q'` the bag that the running-intersection rule gives for it.
Every vertex of `Q` outside `Q'` has all its neighbours in `Q`, so `Q ∩ Q'` separates a vertex
`s` of `Q \ Q'` from a vertex `w` of `Q' \ Q`. Toughness gives `2 * t ≤ |Q ∩ Q'|`.

`del_tough` is the edge-deletion lemma: for an edge `u v` with at least `2 * t` common neighbours
and a set `W` of at least `t` common neighbours whose neighbourhoods stay inside
`{u, v} ∪ N(u) ∪ N(v)`, the graph without the edge `u v` is still `t`-tough. The proof counts
components directly (`card_cc_le`, `card_cc_le_succ`).

`core` takes a smallest set `T ⊆ Q ∩ Q'` that meets the neighbourhood in `Q ∩ Q'` of every
vertex outside `Q`. By `del_tough` and minimal toughness, `T` has at least three elements.
Minimality of `T` gives each `x ∈ T` a private neighbour outside `Q`. Three such pairs form the
net (`no_c4` uses chordality). The claw comes from `s`, `w` and the net.
-/

namespace OMA.Aux_2603_05100_H1

open OMA.S_arxiv_2603_05100

theorem reach_congr {α : Type} (H : SimpleGraph α) {a b a' b' : α} (ha : a = a') (hb : b = b')
    (h : H.Reachable a' b') : H.Reachable a b := by
  subst ha
  subst hb
  exact h

/-- A vertex map that sends edges to reachable pairs sends reachable pairs to reachable pairs. -/
theorem reach_map {α β : Type} (H₁ : SimpleGraph α) (H₂ : SimpleGraph β) (φ : β → α)
    (hadj : ∀ x y, H₂.Adj x y → H₁.Reachable (φ x) (φ y)) (x y : β)
    (h : H₂.Reachable x y) : H₁.Reachable (φ x) (φ y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hxz _ ih => exact (hadj _ _ hxz).trans ih

/-- Component count comparison through a pair of vertex maps. -/
theorem card_cc_le {α β : Type} [Finite β] (H₁ : SimpleGraph α) (H₂ : SimpleGraph β)
    (f : α → β) (φ : β → α) (hφ : ∀ a, φ (f a) = a)
    (hadj : ∀ x y, H₂.Adj x y → H₁.Reachable (φ x) (φ y)) :
    Nat.card H₁.ConnectedComponent ≤ Nat.card H₂.ConnectedComponent := by
  obtain ⟨g, hg⟩ : ∃ g : H₁.ConnectedComponent → H₂.ConnectedComponent,
      ∀ c, g c = H₂.connectedComponentMk (f (Quot.out c)) := ⟨_, fun _ => rfl⟩
  refine Nat.card_le_card_of_injective g ?_
  intro c c' hcc
  rw [hg, hg] at hcc
  have hr : H₂.Reachable (f (Quot.out c)) (f (Quot.out c')) :=
    SimpleGraph.ConnectedComponent.exact hcc
  have hr' : H₁.Reachable (Quot.out c) (Quot.out c') :=
    reach_congr H₁ (hφ _).symm (hφ _).symm (reach_map H₁ H₂ φ hadj _ _ hr)
  have e : H₁.connectedComponentMk (Quot.out c) = H₁.connectedComponentMk (Quot.out c') :=
    SimpleGraph.ConnectedComponent.sound hr'
  exact (Quot.out_eq c).symm.trans (e.trans (Quot.out_eq c'))

/-- Reachability after one edge `a b` is removed. -/
theorem reach_del {α : Type} (H H' : SimpleGraph α) (a b : α)
    (hstep : ∀ x z, H.Adj x z → H'.Adj x z ∨ (x = a ∧ z = b) ∨ (x = b ∧ z = a)) (x y : α)
    (h : H.Reachable x y) :
    H'.Reachable x y ∨ (H'.Reachable x a ∧ H'.Reachable y b) ∨
      (H'.Reachable x b ∧ H'.Reachable y a) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | cons hxz _ ih =>
    rcases hstep _ _ hxz with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ih with i1 | ⟨i1, i2⟩ | ⟨i1, i2⟩
      · exact Or.inl (h1.reachable.trans i1)
      · exact Or.inr (Or.inl ⟨h1.reachable.trans i1, i2⟩)
      · exact Or.inr (Or.inr ⟨h1.reachable.trans i1, i2⟩)
    · subst h1
      subst h2
      rcases ih with i1 | ⟨_, i2⟩ | ⟨_, i2⟩
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, i1.symm⟩)
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, i2⟩)
      · exact Or.inl i2.symm
    · subst h1
      subst h2
      rcases ih with i1 | ⟨_, i2⟩ | ⟨_, i2⟩
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, i1.symm⟩)
      · exact Or.inl i2.symm
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, i2⟩)

/-- Removing one edge adds at most one component. -/
theorem card_cc_le_succ {α : Type} [Finite α] (H H' : SimpleGraph α) (a b : α)
    (hstep : ∀ x z, H.Adj x z → H'.Adj x z ∨ (x = a ∧ z = b) ∨ (x = b ∧ z = a)) :
    Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : H'.ConnectedComponent → Option H.ConnectedComponent,
      ∀ c, g c = if c = H'.connectedComponentMk b then none
        else some (H.connectedComponentMk (Quot.out c)) := ⟨_, fun _ => rfl⟩
  rw [← Finite.card_option]
  refine Nat.card_le_card_of_injective g ?_
  intro c c' hcc
  rw [hg, hg] at hcc
  by_cases hc : c = H'.connectedComponentMk b
  · by_cases hc' : c' = H'.connectedComponentMk b
    · exact hc.trans hc'.symm
    · rw [if_pos hc, if_neg hc'] at hcc
      exact absurd hcc.symm (Option.some_ne_none _)
  · by_cases hc' : c' = H'.connectedComponentMk b
    · rw [if_neg hc, if_pos hc'] at hcc
      exact absurd hcc (Option.some_ne_none _)
    · rw [if_neg hc, if_neg hc'] at hcc
      have hr : H.Reachable (Quot.out c) (Quot.out c') :=
        SimpleGraph.ConnectedComponent.exact (Option.some.inj hcc)
      rcases reach_del H H' a b hstep _ _ hr with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact (Quot.out_eq c).symm.trans
          ((SimpleGraph.ConnectedComponent.sound h).trans (Quot.out_eq c'))
      · exact absurd ((Quot.out_eq c').symm.trans (SimpleGraph.ConnectedComponent.sound h)) hc'
      · exact absurd ((Quot.out_eq c).symm.trans (SimpleGraph.ConnectedComponent.sound h)) hc

/-- The edge-deletion lemma: under the stated hypotheses the graph without the edge `u v`
is still `t`-tough. -/
theorem del_tough (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ) (u v : Fin n)
    (CN W : Finset (Fin n)) (ht : 0 < t) (hT : ToughAtLeast G t) (huv : G.Adj u v)
    (hCN : ∀ y ∈ CN, G.Adj u y ∧ G.Adj v y) (hCNc : 2 * t ≤ (CN.card : ℚ))
    (hWc : t ≤ (W.card : ℚ)) (hWCN : W ⊆ CN)
    (hW : ∀ y ∈ W, ∀ z, G.Adj y z → z = u ∨ z = v ∨ G.Adj u z ∨ G.Adj v z) :
    ToughAtLeast (G.deleteEdges {s(u, v)}) t := by
  classical
  intro S hS
  by_cases hA : ∀ x z : ((↑S : Set (Fin n))ᶜ : Set (Fin n)),
      (G.induce (↑S : Set (Fin n))ᶜ).Adj x z →
      ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ).Reachable x z
  · -- the deleted edge joins no two components
    have hle : componentsAfterRemoving (G.deleteEdges {s(u, v)}) S ≤
        componentsAfterRemoving G S :=
      card_cc_le ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ)
        (G.induce (↑S : Set (Fin n))ᶜ) id id (fun _ => rfl) hA
    have h1 : 1 < componentsAfterRemoving G S := lt_of_lt_of_le hS hle
    have h2 := hT S h1
    have h3 : (componentsAfterRemoving (G.deleteEdges {s(u, v)}) S : ℚ) ≤
        (componentsAfterRemoving G S : ℚ) := by exact_mod_cast hle
    nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]
  · obtain ⟨x, hx⟩ := not_forall.mp hA
    obtain ⟨z, hz⟩ := not_forall.mp hx
    obtain ⟨hadj, hnr⟩ := Classical.not_imp.mp hz
    have hxz : s((x : Fin n), (z : Fin n)) = s(u, v) := by
      by_contra hne
      apply hnr
      have e : ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ).Adj x z :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun h => hne (Set.mem_singleton_iff.mp h)⟩
      exact e.reachable
    obtain ⟨hu, hv, hnr'⟩ : ∃ (hu : u ∈ (↑S : Set (Fin n))ᶜ) (hv : v ∈ (↑S : Set (Fin n))ᶜ),
        ¬ ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      rcases Sym2.eq_iff.mp hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨x, hxm⟩ := x
        obtain ⟨z, hzm⟩ := z
        change x = u at h1
        change z = v at h2
        subst h1
        subst h2
        exact ⟨hxm, hzm, hnr⟩
      · obtain ⟨x, hxm⟩ := x
        obtain ⟨z, hzm⟩ := z
        change x = v at h1
        change z = u at h2
        subst h1
        subst h2
        exact ⟨hzm, hxm, fun h => hnr h.symm⟩
    have hstep : ∀ x z : ((↑S : Set (Fin n))ᶜ : Set (Fin n)),
        (G.induce (↑S : Set (Fin n))ᶜ).Adj x z →
        ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ).Adj x z ∨
          (x = ⟨u, hu⟩ ∧ z = ⟨v, hv⟩) ∨ (x = ⟨v, hv⟩ ∧ z = ⟨u, hu⟩) := by
      intro x z hxz
      by_cases he : s((x : Fin n), (z : Fin n)) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Or.inr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Or.inl
          (SimpleGraph.deleteEdges_adj.mpr ⟨hxz, fun h => he (Set.mem_singleton_iff.mp h)⟩)
    have hI : componentsAfterRemoving (G.deleteEdges {s(u, v)}) S ≤
        componentsAfterRemoving G S + 1 :=
      card_cc_le_succ (G.induce (↑S : Set (Fin n))ᶜ)
        ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ hstep
    have hI' : (componentsAfterRemoving (G.deleteEdges {s(u, v)}) S : ℚ) ≤
        (componentsAfterRemoving G S : ℚ) + 1 := by exact_mod_cast hI
    -- every common neighbour of `u` and `v` lies in `S`
    have hCNS : CN ⊆ S := by
      intro y hy
      by_contra hyS
      obtain ⟨hy1, hy2⟩ := hCN y hy
      apply hnr'
      have hyS' : y ∈ (↑S : Set (Fin n))ᶜ := hyS
      have ne1 : s(u, y) ∉ ({s(u, v)} : Set (Sym2 (Fin n))) := by
        intro h
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hy2.ne h2.symm
        · exact hy1.ne h2.symm
      have ne2 : s(y, v) ∉ ({s(u, v)} : Set (Sym2 (Fin n))) := by
        intro h
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hy1.ne h1.symm
        · exact hy2.ne h1.symm
      have e1 : ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ).Adj ⟨u, hu⟩ ⟨y, hyS'⟩ :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hy1, ne1⟩
      have e2 : ((G.deleteEdges {s(u, v)}).induce (↑S : Set (Fin n))ᶜ).Adj ⟨y, hyS'⟩ ⟨v, hv⟩ :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hy2.symm, ne2⟩
      exact e1.reachable.trans e2.reachable
    by_cases h1 : 1 < componentsAfterRemoving G S
    · -- put `W` back: no two components of `G - S` merge
      have hWS : W ⊆ S := hWCN.trans hCNS
      have huv' : (G.induce (↑S : Set (Fin n))ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      have hWu : ∀ y ∈ W, ∀ (z : Fin n) (hz : z ∈ (↑S : Set (Fin n))ᶜ), G.Adj y z →
          (G.induce (↑S : Set (Fin n))ᶜ).Reachable ⟨u, hu⟩ ⟨z, hz⟩ := by
        intro y hy z hz hyz
        rcases hW y hy z hyz with h | h | h | h
        · exact reach_congr _ rfl (Subtype.ext h) (SimpleGraph.Reachable.refl _)
        · exact reach_congr _ rfl (Subtype.ext h) huv'.reachable
        · have e : (G.induce (↑S : Set (Fin n))ᶜ).Adj ⟨u, hu⟩ ⟨z, hz⟩ := h
          exact e.reachable
        · have e : (G.induce (↑S : Set (Fin n))ᶜ).Adj ⟨v, hv⟩ ⟨z, hz⟩ := h
          exact huv'.reachable.trans e.reachable
      have hmem : ∀ x : Fin n, x ∈ (↑S : Set (Fin n))ᶜ → x ∈ (↑(S \ W) : Set (Fin n))ᶜ := by
        intro x hx h
        exact hx (Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp h)).1)
      have hmem' : ∀ x : Fin n, x ∈ (↑(S \ W) : Set (Fin n))ᶜ → x ∉ W →
          x ∈ (↑S : Set (Fin n))ᶜ := by
        intro x hx hxW h
        exact hx (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp h, hxW⟩))
      obtain ⟨φ, hφW, hφN⟩ : ∃ φ : ((↑(S \ W) : Set (Fin n))ᶜ : Set (Fin n)) →
          ((↑S : Set (Fin n))ᶜ : Set (Fin n)),
          (∀ x, x.1 ∈ W → φ x = ⟨u, hu⟩) ∧ (∀ x, x.1 ∉ W → (φ x).1 = x.1) := by
        refine ⟨fun x => if h : x.1 ∈ W then ⟨u, hu⟩ else ⟨x.1, hmem' x.1 x.2 h⟩, ?_, ?_⟩
        · intro x hx
          exact dif_pos hx
        · intro x hx
          have e : (if h : x.1 ∈ W then (⟨u, hu⟩ : ((↑S : Set (Fin n))ᶜ : Set (Fin n)))
              else ⟨x.1, hmem' x.1 x.2 h⟩) = ⟨x.1, hmem' x.1 x.2 hx⟩ := dif_neg hx
          exact congrArg Subtype.val e
      have hII : componentsAfterRemoving G S ≤ componentsAfterRemoving G (S \ W) := by
        refine card_cc_le (G.induce (↑S : Set (Fin n))ᶜ) (G.induce (↑(S \ W) : Set (Fin n))ᶜ)
          (fun a => ⟨a.1, hmem a.1 a.2⟩) φ ?_ ?_
        · intro a
          have haW : a.1 ∉ W := fun h => a.2 (Finset.mem_coe.mpr (hWS h))
          exact Subtype.ext (hφN ⟨a.1, hmem a.1 a.2⟩ haW)
        · intro x y hxy
          have hxy' : G.Adj x.1 y.1 := hxy
          by_cases hx : x.1 ∈ W
          · by_cases hy : y.1 ∈ W
            · exact reach_congr _ (hφW x hx) (hφW y hy) (SimpleGraph.Reachable.refl _)
            · exact reach_congr _ (hφW x hx) (Subtype.ext (hφN y hy))
                (hWu x.1 hx y.1 (hmem' y.1 y.2 hy) hxy')
          · by_cases hy : y.1 ∈ W
            · exact reach_congr _ (Subtype.ext (hφN x hx)) (hφW y hy)
                (hWu y.1 hy x.1 (hmem' x.1 x.2 hx) hxy'.symm).symm
            · have e : (G.induce (↑S : Set (Fin n))ᶜ).Adj ⟨x.1, hmem' x.1 x.2 hx⟩
                  ⟨y.1, hmem' y.1 y.2 hy⟩ := hxy'
              exact reach_congr _ (Subtype.ext (hφN x hx)) (Subtype.ext (hφN y hy)) e.reachable
      have h1' : 1 < componentsAfterRemoving G (S \ W) := lt_of_lt_of_le h1 hII
      have h2 := hT (S \ W) h1'
      have hcard : ((S \ W).card : ℚ) + (W.card : ℚ) = (S.card : ℚ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hWS
      have hII' : (componentsAfterRemoving G S : ℚ) ≤
          (componentsAfterRemoving G (S \ W) : ℚ) := by exact_mod_cast hII
      nlinarith [mul_le_mul_of_nonneg_left hI' ht.le, mul_le_mul_of_nonneg_left hII' ht.le]
    · have h1' : componentsAfterRemoving G S ≤ 1 := not_lt.mp h1
      have h2 : componentsAfterRemoving (G.deleteEdges {s(u, v)}) S ≤ 2 := by omega
      have h2' : (componentsAfterRemoving (G.deleteEdges {s(u, v)}) S : ℚ) ≤ 2 := by
        exact_mod_cast h2
      have hc : (CN.card : ℚ) ≤ (S.card : ℚ) := by
        exact_mod_cast Finset.card_le_card hCNS
      nlinarith [mul_le_mul_of_nonneg_left h2' ht.le]

/-- `Q ∩ Q'` separates `s` from `w`. -/
theorem sep_count (n : ℕ) (G : SimpleGraph (Fin n)) (Q Q' : Finset (Fin n)) (s w : Fin n)
    (hsQ : s ∈ Q) (hsQ' : s ∉ Q') (hwQ : w ∉ Q)
    (hsimp : ∀ y, y ∈ Q → y ∉ Q' → ∀ z, G.Adj y z → z ∈ Q) :
    1 < componentsAfterRemoving G (Q ∩ Q') := by
  classical
  have hs : s ∈ (↑(Q ∩ Q') : Set (Fin n))ᶜ :=
    fun h => hsQ' (Finset.mem_inter.mp (Finset.mem_coe.mp h)).2
  have hw : w ∈ (↑(Q ∩ Q') : Set (Fin n))ᶜ :=
    fun h => hwQ (Finset.mem_inter.mp (Finset.mem_coe.mp h)).1
  have hreach : ∀ a b : ((↑(Q ∩ Q') : Set (Fin n))ᶜ : Set (Fin n)),
      (G.induce (↑(Q ∩ Q') : Set (Fin n))ᶜ).Reachable a b → a.1 ∈ Q → b.1 ∈ Q := by
    intro a b h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact id
    | @cons a c _ hac _ ih =>
      intro ha
      have haQ' : a.1 ∉ Q' :=
        fun h => a.2 (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, h⟩))
      exact ih (hsimp a.1 ha haQ' c.1 hac)
  have hne : (G.induce (↑(Q ∩ Q') : Set (Fin n))ᶜ).connectedComponentMk ⟨s, hs⟩ ≠
      (G.induce (↑(Q ∩ Q') : Set (Fin n))ᶜ).connectedComponentMk ⟨w, hw⟩ := by
    intro h
    exact hwQ (hreach _ _ (SimpleGraph.ConnectedComponent.exact h) hsQ)
  exact Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne _ _ hne)

/-- Chordality excludes the 4-cycle `x1 d1 d2 x2`. -/
theorem no_c4 (n : ℕ) (G : SimpleGraph (Fin n)) (hch : Chordal G) (x1 x2 d1 d2 : Fin n)
    (h12 : G.Adj x1 x2) (h1 : G.Adj x1 d1) (h2 : G.Adj x2 d2)
    (n12 : ¬ G.Adj x1 d2) (n21 : ¬ G.Adj x2 d1) (e12 : x1 ≠ d2) (e21 : x2 ≠ d1) :
    ¬ G.Adj d1 d2 := by
  intro hd
  have h4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have hmap : ∀ a b : Fin 4, G.Adj (![x1, d1, d2, x2] a) (![x1, d1, d2, x2] b) ↔
      (SimpleGraph.cycleGraph 4).Adj a b := by
    intro a b
    rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl
    · exact iff_of_false (fun h => h.ne rfl) (by decide)
    · exact iff_of_true h1 (by decide)
    · exact iff_of_false n12 (by decide)
    · exact iff_of_true h12 (by decide)
    · exact iff_of_true h1.symm (by decide)
    · exact iff_of_false (fun h => h.ne rfl) (by decide)
    · exact iff_of_true hd (by decide)
    · exact iff_of_false (fun h => n21 h.symm) (by decide)
    · exact iff_of_false (fun h => n12 h.symm) (by decide)
    · exact iff_of_true hd.symm (by decide)
    · exact iff_of_false (fun h => h.ne rfl) (by decide)
    · exact iff_of_true h2.symm (by decide)
    · exact iff_of_true h12.symm (by decide)
    · exact iff_of_false n21 (by decide)
    · exact iff_of_true h2 (by decide)
    · exact iff_of_false (fun h => h.ne rfl) (by decide)
  have hinj : Function.Injective ![x1, d1, d2, x2] := by
    intro a b hab
    rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hab h1.ne
    · exact absurd hab e12
    · exact absurd hab h12.ne
    · exact absurd hab h1.ne.symm
    · rfl
    · exact absurd hab hd.ne
    · exact absurd hab e21.symm
    · exact absurd hab e12.symm
    · exact absurd hab hd.ne.symm
    · rfl
    · exact absurd hab h2.ne.symm
    · exact absurd hab h12.ne.symm
    · exact absurd hab e21
    · exact absurd hab h2.ne
    · rfl
  exact (hch 4 le_rfl).false ⟨⟨![x1, d1, d2, x2], hinj⟩, fun {a b} => hmap a b⟩

/-- A centre with three distinct pairwise nonadjacent neighbours is an induced claw. -/
theorem claw_of (n : ℕ) (G : SimpleGraph (Fin n)) (z a b c : Fin n)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    ∃ (z : Fin n) (d : Fin 3 ↪ Fin n), (∀ i, G.Adj z (d i)) ∧
      Pairwise (fun i j => ¬ G.Adj (d i) (d j)) := by
  classical
  have hUc : ({a, b, c} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, nab, nac, nbc, rfl⟩
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ ({a, b, c} : Finset (Fin n))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe, hUc])
  have hmem : ∀ p ∈ ({a, b, c} : Finset (Fin n)), p = a ∨ p = b ∨ p = c := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | hp
    · exact Or.inl h
    · rcases Finset.mem_insert.mp hp with h | hp
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp hp))
  have hz : ∀ p ∈ ({a, b, c} : Finset (Fin n)), G.Adj z p := by
    intro p hp
    rcases hmem p hp with h | h | h
    · rw [h]
      exact hza
    · rw [h]
      exact hzb
    · rw [h]
      exact hzc
  have hU : ∀ p ∈ ({a, b, c} : Finset (Fin n)), ∀ q ∈ ({a, b, c} : Finset (Fin n)),
      p ≠ q → ¬ G.Adj p q := by
    intro p hp q hq hpq
    rcases hmem p hp with h | h | h <;> rcases hmem q hq with h' | h' | h'
    · exact absurd (h.trans h'.symm) hpq
    · rw [h, h']
      exact hab
    · rw [h, h']
      exact hac
    · rw [h, h']
      exact fun k => hab k.symm
    · exact absurd (h.trans h'.symm) hpq
    · rw [h, h']
      exact hbc
    · rw [h, h']
      exact fun k => hac k.symm
    · rw [h, h']
      exact fun k => hbc k.symm
    · exact absurd (h.trans h'.symm) hpq
  refine ⟨z, ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩,
    fun i => hz _ (e i).2, ?_⟩
  intro i j hij
  exact hU _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h)))

/-- The net and the claw from a simplicial last bag `Q` and its parent bag `Q'`. -/
theorem core (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ) (hch : Chordal G) (ht : 1 < t)
    (hmt : MinimallyTough G t) (Q Q' : Finset (Fin n))
    (hQ : G.IsClique (Q : Set (Fin n))) (hQ' : G.IsClique (Q' : Set (Fin n)))
    (s w : Fin n) (hsQ : s ∈ Q) (hsQ' : s ∉ Q') (hwQ' : w ∈ Q') (hwQ : w ∉ Q)
    (hsimp : ∀ y, y ∈ Q → y ∉ Q' → ∀ z, G.Adj y z → z ∈ Q) :
    (∃ x d : Fin 3 → Fin n,
      Pairwise (fun i j => G.Adj (x i) (x j)) ∧
      Pairwise (fun i j => ¬ G.Adj (d i) (d j)) ∧
      ∀ i j, G.Adj (x i) (d j) ↔ i = j) ∧
    (∃ (z : Fin n) (d : Fin 3 ↪ Fin n), (∀ i, G.Adj z (d i)) ∧
      Pairwise (fun i j => ¬ G.Adj (d i) (d j))) := by
  classical
  obtain ⟨hT, -, hmin⟩ := hmt
  have ht0 : (0 : ℚ) < t := by linarith
  have hQadj : ∀ a b, a ∈ Q → b ∈ Q → a ≠ b → G.Adj a b :=
    fun a b ha hb hab => hQ (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
  have hQ'adj : ∀ a b, a ∈ Q' → b ∈ Q' → a ≠ b → G.Adj a b :=
    fun a b ha hb hab => hQ' (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
  -- size of the separator
  have hsep := sep_count n G Q Q' s w hsQ hsQ' hwQ hsimp
  have hS0 := hT (Q ∩ Q') hsep
  have hsep2 : 2 ≤ componentsAfterRemoving G (Q ∩ Q') := hsep
  have hc2 : (2 : ℚ) ≤ (componentsAfterRemoving G (Q ∩ Q') : ℚ) := by exact_mod_cast hsep2
  have hS0t : 2 * t ≤ ((Q ∩ Q').card : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_left hc2 ht0.le]
  have hS03 : 3 ≤ (Q ∩ Q').card := by
    have h2 : (2 : ℚ) < ((Q ∩ Q').card : ℚ) := by linarith
    have h2' : 2 < (Q ∩ Q').card := by exact_mod_cast h2
    exact h2'
  -- hitting sets
  obtain ⟨Hit, hHit⟩ : ∃ Hit : Finset (Fin n) → Prop, ∀ T, Hit T ↔
      ∀ z, z ∉ Q → (∃ y ∈ Q ∩ Q', G.Adj y z) → ∃ x ∈ T, G.Adj x z :=
    ⟨_, fun _ => Iff.rfl⟩
  -- no pair of separator vertices is a hitting set
  have hpair : ∀ u v, u ∈ Q ∩ Q' → v ∈ Q ∩ Q' → u ≠ v → ¬ Hit {u, v} := by
    intro u v hu hv huv hH
    rw [hHit] at hH
    obtain ⟨huQ, huQ'⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvQ, hvQ'⟩ := Finset.mem_inter.mp hv
    have hadj : G.Adj u v := hQadj u v huQ hvQ huv
    have hsW0 : s ∉ (Q ∩ Q') \ {u, v} :=
      fun h => hsQ' (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
    have hwW : w ∉ insert s ((Q ∩ Q') \ {u, v}) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hwQ (h ▸ hsQ)
      · exact hwQ (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1
    have hsub : ({u, v} : Finset (Fin n)) ⊆ Q ∩ Q' := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact hu
      · rw [Finset.mem_singleton.mp h]
        exact hv
    have hc0 : ((Q ∩ Q') \ {u, v}).card = (Q ∩ Q').card - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair_eq_two_iff.mpr huv]
    have hcW : (insert s ((Q ∩ Q') \ {u, v})).card + 1 = (Q ∩ Q').card := by
      rw [Finset.card_insert_of_notMem hsW0, hc0]
      omega
    have hcCN : (insert w (insert s ((Q ∩ Q') \ {u, v}))).card = (Q ∩ Q').card := by
      rw [Finset.card_insert_of_notMem hwW]
      exact hcW
    have hcWq : ((insert s ((Q ∩ Q') \ {u, v})).card : ℚ) + 1 = ((Q ∩ Q').card : ℚ) := by
      exact_mod_cast hcW
    have hcCNq : ((insert w (insert s ((Q ∩ Q') \ {u, v}))).card : ℚ) =
        ((Q ∩ Q').card : ℚ) := by
      exact_mod_cast hcCN
    have hWQ : ∀ y ∈ insert s ((Q ∩ Q') \ {u, v}), y ∈ Q ∧ y ≠ u ∧ y ≠ v := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact ⟨hsQ, fun k => hsQ' (k ▸ huQ'), fun k => hsQ' (k ▸ hvQ')⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        refine ⟨(Finset.mem_inter.mp h1).1, fun k => h2 ?_, fun k => h2 ?_⟩
        · rw [k]
          exact Finset.mem_insert_self _ _
        · rw [k]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine hmin s(u, v) ((SimpleGraph.mem_edgeSet G).mpr hadj)
      (del_tough n G t u v (insert w (insert s ((Q ∩ Q') \ {u, v})))
        (insert s ((Q ∩ Q') \ {u, v})) ht0 hT hadj ?_ ?_ ?_ (Finset.subset_insert _ _) ?_)
    · intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
        exact ⟨hQ'adj u w huQ' hwQ' (fun k => hwQ (k ▸ huQ)),
          hQ'adj v w hvQ' hwQ' (fun k => hwQ (k ▸ hvQ))⟩
      · obtain ⟨h1, h2, h3⟩ := hWQ y h
        exact ⟨hQadj u y huQ h1 (Ne.symm h2), hQadj v y hvQ h1 (Ne.symm h3)⟩
    · linarith
    · linarith
    · intro y hy z hyz
      obtain ⟨hyQ, -, -⟩ := hWQ y hy
      by_cases hz : z ∈ Q
      · by_cases hzu : z = u
        · exact Or.inl hzu
        · exact Or.inr (Or.inr (Or.inl (hQadj u z huQ hz (Ne.symm hzu))))
      · have hyQ' : y ∈ Q' := by
          by_contra hyQ'
          exact hz (hsimp y hyQ hyQ' z hyz)
        obtain ⟨x, hx, hxz⟩ := hH z hz ⟨y, Finset.mem_inter.mpr ⟨hyQ, hyQ'⟩, hyz⟩
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h] at hxz
          exact Or.inr (Or.inr (Or.inl hxz))
        · rw [Finset.mem_singleton.mp h] at hxz
          exact Or.inr (Or.inr (Or.inr hxz))
  -- a smallest hitting set inside the separator
  have hex : ∃ k, ∃ T : Finset (Fin n), T ⊆ Q ∩ Q' ∧ Hit T ∧ T.card = k :=
    ⟨(Q ∩ Q').card, Q ∩ Q', subset_rfl,
      (hHit _).mpr (fun z _ h => h), rfl⟩
  obtain ⟨T, hTS, hTH, hTk⟩ := Nat.find_spec hex
  have hTmin : ∀ T' : Finset (Fin n), T' ⊆ Q ∩ Q' → Hit T' → T.card ≤ T'.card := by
    intro T' h1 h2
    rw [hTk]
    exact Nat.find_min' hex ⟨T', h1, h2, rfl⟩
  have hT3 : 3 ≤ T.card := by
    by_contra hlt
    obtain ⟨U, hTU, hUS, hUc⟩ :=
      Finset.exists_subsuperset_card_eq hTS (by omega : T.card ≤ 2) (by omega : 2 ≤ (Q ∩ Q').card)
    obtain ⟨u, v, huv, hUeq⟩ := Finset.card_eq_two.mp hUc
    have hu : u ∈ Q ∩ Q' := hUS (by rw [hUeq]; exact Finset.mem_insert_self _ _)
    have hv : v ∈ Q ∩ Q' :=
      hUS (by rw [hUeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    apply hpair u v hu hv huv
    rw [hHit]
    intro z hz hy
    obtain ⟨x, hx, hxz⟩ := (hHit T).mp hTH z hz hy
    exact ⟨x, hUeq ▸ hTU hx, hxz⟩
  -- three elements of `T`
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hT3)
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → Fin n, ∀ i, x i = (e i).1 := ⟨_, fun _ => rfl⟩
  have hxT : ∀ i, x i ∈ T := fun i => by rw [hx]; exact (e i).2
  have hxinj : ∀ i j, x i = x j → i = j := by
    intro i j h
    rw [hx, hx] at h
    exact e.injective (Subtype.ext h)
  have hxQ : ∀ i, x i ∈ Q := fun i => (Finset.mem_inter.mp (hTS (hxT i))).1
  have hxQ' : ∀ i, x i ∈ Q' := fun i => (Finset.mem_inter.mp (hTS (hxT i))).2
  -- private neighbours
  have hd : ∀ i : Fin 3, ∃ z, z ∉ Q ∧ G.Adj (x i) z ∧ ∀ j, j ≠ i → ¬ G.Adj (x j) z := by
    intro i
    have hnH : ¬ Hit (T.erase (x i)) := fun h =>
      absurd (hTmin _ ((Finset.erase_subset _ _).trans hTS) h)
        (not_le.mpr (Finset.card_erase_lt_of_mem (hxT i)))
    rw [hHit] at hnH
    by_contra hcon
    apply hnH
    intro z hzQ hy
    obtain ⟨x', hx'T, hx'z⟩ := (hHit T).mp hTH z hzQ hy
    by_cases hx' : x' = x i
    · subst hx'
      by_contra hno
      apply hcon
      refine ⟨z, hzQ, hx'z, ?_⟩
      intro j hj hadj
      exact hno ⟨x j, Finset.mem_erase.mpr ⟨fun h => hj (hxinj _ _ h), hxT j⟩, hadj⟩
    · exact ⟨x', Finset.mem_erase.mpr ⟨hx', hx'T⟩, hx'z⟩
  choose d hdQ hdx hdn using hd
  have hxx : Pairwise (fun i j => G.Adj (x i) (x j)) := by
    intro i j hij
    exact hQadj _ _ (hxQ i) (hxQ j) (fun h => hij (hxinj _ _ h))
  have hxd : ∀ i j, x i ≠ d j := fun i j h => hdQ j (h ▸ hxQ i)
  have hdd : Pairwise (fun i j => ¬ G.Adj (d i) (d j)) := by
    intro i j hij
    exact no_c4 n G hch (x i) (x j) (d i) (d j) (hxx hij) (hdx i) (hdx j)
      (hdn j i hij) (hdn i j hij.symm) (hxd i j) (hxd j i)
  have hiff : ∀ i j, G.Adj (x i) (d j) ↔ i = j := by
    intro i j
    constructor
    · intro h
      by_contra hne
      exact hdn j i hne h
    · intro h
      rw [h]
      exact hdx j
  refine ⟨⟨x, d, hxx, hdd, hiff⟩, ?_⟩
  -- the claw
  have hsN : ∀ z, G.Adj s z → z ∈ Q := hsimp s hsQ hsQ'
  by_cases hall : ∀ i, G.Adj w (d i)
  · refine ⟨w, ⟨d, ?_⟩, hall, hdd⟩
    intro i j hij
    exact (hiff i j).mp (hij ▸ hdx i)
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    obtain ⟨j, hj⟩ := exists_ne i
    have hwx : ∀ k, w ≠ x k := fun k h => hwQ (h ▸ hxQ k)
    have hwd : w ≠ d i := by
      intro h
      have h1 : G.Adj w (x j) := hQ'adj w (x j) hwQ' (hxQ' j) (hwx j)
      rw [h] at h1
      exact hdn i j hj h1.symm
    exact claw_of n G (x i) s w (d i)
      (hQadj (x i) s (hxQ i) hsQ (fun h => hsQ' (h ▸ hxQ' i)))
      (hQ'adj (x i) w (hxQ' i) hwQ' (fun h => hwx i h.symm))
      (hdx i)
      (fun h => hwQ (hsN w h))
      (fun h => hdQ i (hsN _ h))
      hi
      (fun h => hwQ (h ▸ hsQ))
      (fun h => hdQ i (h ▸ hsQ))
      hwd

end OMA.Aux_2603_05100_H1

theorem OMA.solution : OMA.R_arxiv_2603_05100_R1.H1 := by
  intro n G t hch ht hmt hbags
  obtain ⟨m, bag, hclq, hedge, -, hnsub, hrip⟩ := hbags
  obtain ⟨j, hj, hjk⟩ := hrip (Fin.last (m + 1)) (Nat.succ_pos m)
  obtain ⟨s, hsQ, hsQ'⟩ := Finset.not_subset.mp (hnsub (Fin.last (m + 1)) j hj.ne')
  obtain ⟨w, hwQ', hwQ⟩ := Finset.not_subset.mp (hnsub j (Fin.last (m + 1)) hj.ne)
  refine OMA.Aux_2603_05100_H1.core n G t hch ht hmt (bag (Fin.last (m + 1))) (bag j)
    (hclq _) (hclq _) s w hsQ hsQ' hwQ' hwQ ?_
  intro y hyQ hyQ' z hyz
  obtain ⟨k, hyk, hzk⟩ := hedge y z hyz
  rcases lt_or_eq_of_le (Fin.le_last k) with hk | hk
  · exact absurd (hjk k hk (Finset.mem_inter.mpr ⟨hyQ, hyk⟩)) hyQ'
  · rw [← hk]
    exact hzk
