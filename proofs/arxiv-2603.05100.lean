import OMAStatements.S_arxiv_2603_05100
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction arxiv-2603.05100.R1.

/-!
An induced net is a triangle with three pendant vertices, one at each corner.
An induced claw is a vertex adjacent to three pairwise nonadjacent vertices.
The reduction uses a running-intersection ordering of the maximal cliques.
-/
open OMA.S_arxiv_2603_05100
namespace OMA.R_arxiv_2603_05100_R1

/-- A hypothetical counterexample with a clique order contains an induced net and an induced claw. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
  Chordal G → 1 < t → MinimallyTough G t →
  (∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j)) →
  (∃ x d : Fin 3 → Fin n,
    Pairwise (fun i j => G.Adj (x i) (x j)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)) ∧
    ∀ i j, G.Adj (x i) (d j) ↔ i = j) ∧
  (∃ (z : Fin n) (d : Fin 3 ↪ Fin n), (∀ i, G.Adj z (d i)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)))

/-- The clique-order characterization, in the direction needed for the reduction. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ≠ ⊤ → Chordal G →
  ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j)

/-- Exclude chordal counterexamples that contain both induced subgraphs. -/
def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
  G ≠ ⊤ → Chordal G → 1 < t →
  ((∃ x d : Fin 3 → Fin n,
    Pairwise (fun i j => G.Adj (x i) (x j)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)) ∧
    ∀ i j, G.Adj (x i) (d j) ↔ i = j) ∧
  (∃ (z : Fin n) (d : Fin 3 ↪ Fin n), (∀ i, G.Adj z (d i)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)))) → ¬ MinimallyTough G t


end OMA.R_arxiv_2603_05100_R1

-- Adapted from proofs/arxiv-2603.05100.R1.H1.lean.
namespace Child0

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

theorem result : OMA.R_arxiv_2603_05100_R1.H1 := by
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

end Child0

-- Adapted from proofs/arxiv-2603.05100.R1.H2.lean.
namespace Child1

namespace ChordalAux

open Classical

variable {V : Type} (G : SimpleGraph V)

def RX (X : Finset V) (u w : V) : Prop := G.Adj u w ∧ u ∈ X ∧ w ∈ X

lemma rtg_symm {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) :
    Relation.ReflTransGen (RX G X) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.1.symm, hst.2.2, hst.2.1⟩ ih

lemma rtg_mem {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    w ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hst _ => exact hst.2.2

lemma rtg_path {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    ∃ (r : ℕ) (p : ℕ → V), p 0 = u ∧ p r = w ∧ (∀ i ≤ r, p i ∈ X) ∧
      ∀ i < r, G.Adj (p i) (p (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail c d _ hst ih =>
    obtain ⟨r, p, h0, hr, hX, hadj⟩ := ih
    refine ⟨r+1, fun i => if i ≤ r then p i else d, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases h : i ≤ r
      · simp only [h, if_true]; exact hX i h
      · simp only [h, if_false]; exact hst.2.2
    · intro i hi
      by_cases h : i + 1 ≤ r
      · simp only [h, if_true, show i ≤ r by omega]; exact hadj i (by omega)
      · have : i = r := by omega
        subst this
        simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [hr]; exact hst.1

def IsPathIn (X : Finset V) (x y : V) (r : ℕ) (p : ℕ → V) : Prop :=
  p 0 = x ∧ p r = y ∧ (∀ i < r, G.Adj (p i) (p (i+1))) ∧ ∀ i, 0 < i → i < r → p i ∈ X

lemma short_adj {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ r) (h : G.Adj (p i) (p j)) :
    IsPathIn G X x y (r - (j - i - 1)) (fun t => if t ≤ i then p t else p (t + (j - i - 1))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp only [show ¬ r - (j - i - 1) ≤ i by omega, if_false]
    rw [show r - (j - i - 1) + (j - i - 1) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t - 1) = j by omega]; exact h
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma short_eq {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ r) (h : p i = p j) :
    IsPathIn G X x y (r - (j - i)) (fun t => if t ≤ i then p t else p (t + (j - i))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases hc : r - (j - i) ≤ i
    · simp only [hc, if_true]
      have : r - (j - i) = i := by omega
      rw [this, h, show j = r by omega, hr]
    · simp only [hc, if_false]
      rw [show r - (j - i) + (j - i) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t) = j + 1 by omega, h]; exact hadj j (by omega)
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma sub_val_eq {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (k - b + a) % k = if b ≤ a then a - b else k - b + a := by
  split_ifs with h
  · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma no_cycle
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (k : ℕ) (hk : 4 ≤ k) (g : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → g i = g j → i = j)
    (hadj : ∀ i j, i < k → j < k → (G.Adj (g i) (g j) ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)))) : False := by
  have e : SimpleGraph.cycleGraph k ↪g G :=
    { toFun := fun a => g a.val
      inj' := fun a b hab => Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
      map_rel_iff' := by
        intro a b
        show G.Adj (g a.val) (g b.val) ↔ _
        rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub,
          sub_val_eq a.isLt b.isLt, sub_val_eq b.isLt a.isLt]
        rw [hadj a.val b.val a.isLt b.isLt]
        have := a.isLt; have := b.isLt
        split_ifs <;> omega }
  exact (hG k hk).false e

/-- vertices of `U` outside the closed neighbourhood of `b` -/
noncomputable def Xs (U : Finset V) (b : V) : Finset V := U.filter (fun z => z ≠ b ∧ ¬ G.Adj b z)

noncomputable def Cs (U : Finset V) (a b : V) : Finset V :=
  (Xs G U b).filter (fun z => Relation.ReflTransGen (RX G (Xs G U b)) a z)

noncomputable def Ss (U : Finset V) (a b : V) : Finset V :=
  U.filter (fun s => G.Adj b s ∧ ∃ c ∈ Cs G U a b, G.Adj s c)

lemma rtg_to_C {U : Finset V} {a b z : V} (ha : a ∈ Xs G U b)
    (h : Relation.ReflTransGen (RX G (Xs G U b)) a z) :
    Relation.ReflTransGen (RX G (Cs G U a b)) a z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hac hst ih =>
    refine Relation.ReflTransGen.tail ih ⟨hst.1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.1, hac⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.2, Relation.ReflTransGen.tail hac hst⟩

lemma C_conn {U : Finset V} {a b x y : V} (ha : a ∈ Xs G U b) (hx : x ∈ Cs G U a b)
    (hy : y ∈ Cs G U a b) : Relation.ReflTransGen (RX G (Cs G U a b)) x y :=
  (rtg_symm G (rtg_to_C G ha (Finset.mem_filter.mp hx).2)).trans
    (rtg_to_C G ha (Finset.mem_filter.mp hy).2)

lemma S_clique
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} {a b : V} (ha : a ∈ Xs G U b) :
    ∀ x ∈ Ss G U a b, ∀ y ∈ Ss G U a b, x ≠ y → G.Adj x y := by
  intro x hx y hy hne
  by_contra hxy
  obtain ⟨-, hbx, x', hx'C, hxx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hby, y', hy'C, hyy'⟩ := Finset.mem_filter.mp hy
  obtain ⟨s, q, hq0, hqs, hqC, hqadj⟩ :=
    rtg_path G (C_conn G ha hx'C hy'C) hx'C
  have hex : ∃ r, ∃ p, IsPathIn G (Cs G U a b) x y r p := by
    refine ⟨s + 2, fun i => if i = 0 then x else if i ≤ s + 1 then q (i - 1) else y,
      ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [hq0, hxx']
      · by_cases h1 : i + 1 ≤ s + 1
        · simp only [h0, if_false, show i + 1 ≠ 0 by omega, h1, if_true,
            show i ≤ s + 1 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]; exact hqadj _ (by omega)
        · have : i = s + 1 := by omega
          subst this
          simp only [h0, if_false, le_refl, if_true, show s + 1 + 1 ≠ 0 by omega,
            show ¬ s + 1 + 1 ≤ s + 1 by omega]
          rw [show s + 1 - 1 = s by omega, hqs]; exact hyy'.symm
    · intro i hi0 hi
      simp only [show i ≠ 0 by omega, show i ≤ s + 1 by omega, if_true, if_false]
      exact hqC _ (by omega)
  classical
  obtain ⟨r, p, hp, hmin⟩ : ∃ r p, IsPathIn G (Cs G U a b) x y r p ∧
      ∀ m, (∃ p, IsPathIn G (Cs G U a b) x y m p) → r ≤ m :=
    ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec,
      fun m hm => Nat.find_min' hex hm⟩
  have hp' := hp
  obtain ⟨h0, hr, hadj, hin⟩ := hp'
  have hr2 : 2 ≤ r := by
    by_contra hlt
    rcases (show r = 0 ∨ r = 1 by omega) with h | h
    · apply hne; rw [← h0, ← hr, h]
    · apply hxy; rw [← h0, ← hr, h]; exact hadj 0 (by omega)
  have M1 : ∀ i j, i + 2 ≤ j → j ≤ r → ¬ G.Adj (p i) (p j) := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_adj G hp hij hj h⟩
    omega
  have M2 : ∀ i j, i < j → j ≤ r → p i ≠ p j := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_eq G hp hij hj h⟩
    omega
  have hinX : ∀ i, 0 < i → i < r → p i ≠ b ∧ ¬ G.Adj b (p i) := by
    intro i h1 h2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hin i h1 h2)).1).2
    exact this
  have hpb : ∀ i, i ≤ r → (G.Adj (p i) b ↔ (i = 0 ∨ i = r)) := by
    intro i hi
    constructor
    · intro h
      by_contra hc
      exact (hinX i (by omega) (by omega)).2 h.symm
    · rintro (h | h)
      · subst h; rw [h0]; exact hbx.symm
      · subst h; rw [hr]; exact hby.symm
  have hpb' : ∀ i, i ≤ r → p i ≠ b := by
    intro i hi h
    rcases (show i = 0 ∨ i = r ∨ (0 < i ∧ i < r) by omega) with h' | h' | h'
    · subst h'; rw [h0] at h; subst h; exact G.irrefl hbx
    · subst h'; rw [hr] at h; subst h; exact G.irrefl hby
    · exact (hinX i h'.1 h'.2).1 h
  have hpp : ∀ i j, i ≤ r → j ≤ r → (G.Adj (p i) (p j) ↔ (j = i + 1 ∨ i = j + 1)) := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hc
      rcases (show i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j by omega) with h' | h' | h'
      · exact M1 i j h' hj h
      · exact M1 j i h' hi h.symm
      · subst h'; exact G.irrefl h
    · rintro (h | h)
      · subst h; exact hadj i (by omega)
      · subst h; exact (hadj j (by omega)).symm
  apply no_cycle G hG (r + 2) (by omega) (fun i => if i ≤ r then p i else b)
  · intro i j hi hj hij
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false] at hij
    · by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact M2 i j h h2 hij
      · exact M2 j i h h1 hij.symm
    · exact absurd hij (hpb' i h1)
    · exact absurd hij.symm (hpb' j h2)
    · omega
  · intro i j hi hj
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false]
    · rw [hpp i j h1 h2]; omega
    · rw [hpb i h1]; omega
    · rw [G.adj_comm, hpb j h2]; omega
    · simp only [SimpleGraph.irrefl, false_iff]; omega

def Simp (U : Finset V) (v : V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

def Dirac (U : Finset V) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) ∨
    ∃ c ∈ U, ∃ d ∈ U, c ≠ d ∧ ¬ G.Adj c d ∧ Simp G U c ∧ Simp G U d

lemma pick {K S U : Finset V} {k0 : V} (hk0 : k0 ∈ K)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hcl : ∀ c ∈ K, ∀ w ∈ U, G.Adj c w → w ∈ K ∨ w ∈ S)
    (hD : Dirac G (K ∪ S)) : ∃ c ∈ K, Simp G U c := by
  have transfer : ∀ c ∈ K, Simp G (K ∪ S) c → Simp G U c := by
    intro c hc hs x hx y hy hcx hcy hxy
    exact hs x (Finset.mem_union.mpr (hcl c hc x hx hcx)) y
      (Finset.mem_union.mpr (hcl c hc y hy hcy)) hcx hcy hxy
  rcases hD with hcomp | ⟨c, hc, d, hd, hcd, hnadj, hsc, hsd⟩
  · refine ⟨k0, hk0, ?_⟩
    intro x hx y hy hcx hcy hxy
    exact hcomp x (Finset.mem_union.mpr (hcl k0 hk0 x hx hcx)) y
      (Finset.mem_union.mpr (hcl k0 hk0 y hy hcy)) hxy
  · by_cases hcK : c ∈ K
    · exact ⟨c, hcK, transfer c hcK hsc⟩
    · by_cases hdK : d ∈ K
      · exact ⟨d, hdK, transfer d hdK hsd⟩
      · exfalso
        have hcS : c ∈ S := by
          rcases Finset.mem_union.mp hc with h | h
          · exact absurd h hcK
          · exact h
        have hdS : d ∈ S := by
          rcases Finset.mem_union.mp hd with h | h
          · exact absurd h hdK
          · exact h
        exact hnadj (hS c hcS d hdS hcd)

noncomputable def Ds (U : Finset V) (a b : V) : Finset V :=
  (U \ Ss G U a b).filter (fun z => Relation.ReflTransGen (RX G (U \ Ss G U a b)) b z)

lemma dirac (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Dirac G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hcomp : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y
  · exact Or.inl hcomp
  right
  push Not at hcomp
  obtain ⟨a, haU, b, hbU, hab, hnab⟩ := hcomp
  have haX : a ∈ Xs G U b := Finset.mem_filter.mpr ⟨haU, hab, fun h => hnab h.symm⟩
  have haC : a ∈ Cs G U a b := Finset.mem_filter.mpr ⟨haX, Relation.ReflTransGen.refl⟩
  have hXU : Xs G U b ⊆ U := Finset.filter_subset _ _
  have hCX : Cs G U a b ⊆ Xs G U b := Finset.filter_subset _ _
  have hSU : Ss G U a b ⊆ U := Finset.filter_subset _ _
  have hDU : Ds G U a b ⊆ U := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hbD : b ∈ Ds G U a b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbU, ?_⟩, Relation.ReflTransGen.refl⟩
    intro h; exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hbC : b ∉ Cs G U a b := fun h => (Finset.mem_filter.mp (hCX h)).2.1 rfl
  have hS := S_clique G hG haX
  -- closure of C
  have hclC : ∀ c ∈ Cs G U a b, ∀ w ∈ U, G.Adj c w → w ∈ Cs G U a b ∨ w ∈ Ss G U a b := by
    intro c hc w hw hcw
    have hcX := hCX hc
    by_cases hwX : w ∈ Xs G U b
    · left
      exact Finset.mem_filter.mpr ⟨hwX,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hc).2 ⟨hcw, hcX, hwX⟩⟩
    · right
      have hwb : w ≠ b := by
        rintro rfl; exact (Finset.mem_filter.mp hcX).2.2 hcw.symm
      have hbw : G.Adj b w := by
        by_contra h; exact hwX (Finset.mem_filter.mpr ⟨hw, hwb, h⟩)
      exact Finset.mem_filter.mpr ⟨hw, hbw, c, hc, hcw.symm⟩
  -- D avoids C
  have hDC : ∀ z ∈ Ds G U a b, z ∉ Cs G U a b := by
    intro z hz
    have hr := (Finset.mem_filter.mp hz).2
    induction hr with
    | refl => exact hbC
    | @tail c d _ hst ih =>
      intro hdC
      apply ih
      · exact Finset.mem_filter.mpr ⟨hst.2.1, by assumption⟩
      · rcases hclC d hdC c (Finset.mem_sdiff.mp hst.2.1).1 hst.1.symm with h | h
        · exact h
        · exact absurd h (Finset.mem_sdiff.mp hst.2.1).2
  have hclD : ∀ d ∈ Ds G U a b, ∀ w ∈ U, G.Adj d w → w ∈ Ds G U a b ∨ w ∈ Ss G U a b := by
    intro d hd w hw hdw
    by_cases hwS : w ∈ Ss G U a b
    · exact Or.inr hwS
    · left
      have hdY := (Finset.mem_filter.mp hd).1
      have hwY : w ∈ U \ Ss G U a b := Finset.mem_sdiff.mpr ⟨hw, hwS⟩
      exact Finset.mem_filter.mpr ⟨hwY,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hd).2 ⟨hdw, hdY, hwY⟩⟩
  have hDS : ∀ z ∈ Ds G U a b, z ∉ Ss G U a b := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
  have hlt1 : Cs G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset (hCX.trans hXU) hSU)]
    refine ⟨b, hbU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hbC h
    · exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hlt2 : Ds G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset hDU hSU)]
    refine ⟨a, haU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hDC a h haC
    · exact hnab (Finset.mem_filter.mp h).2.1.symm
  obtain ⟨c, hc, hsc⟩ := pick G haC hS hclC (ih _ hlt1)
  obtain ⟨d, hd, hsd⟩ := pick G hbD hS hclD (ih _ hlt2)
  refine ⟨c, hXU (hCX hc), d, hDU hd, ?_, ?_, hsc, hsd⟩
  · rintro rfl; exact hDC c hd hc
  · intro h
    rcases hclC c hc d (hDU hd) h with h' | h'
    · exact hDC d hd h'
    · exact hDS d hd h'

def Cl (K : Finset V) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y

def Bags (U : Finset V) : Prop := ∃ (L : ℕ) (bag : ℕ → Finset V),
  (∀ i < L, bag i ⊆ U) ∧ (∀ i < L, (bag i).Nonempty) ∧ (∀ i < L, Cl G (bag i)) ∧
  (∀ K ⊆ U, K.Nonempty → Cl G K → ∃ i < L, K ⊆ bag i) ∧
  (∀ i < L, ∀ j < L, i ≠ j → ¬ bag i ⊆ bag j) ∧
  (∀ i < L, 0 < i → ∃ j < i, ∀ k < i, bag i ∩ bag k ⊆ bag j)

lemma simp_exists (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} (hU : U.Nonempty) : ∃ v ∈ U, Simp G U v := by
  rcases dirac G hG U with h | ⟨c, hc, _, _, _, _, hsc, _⟩
  · obtain ⟨v, hv⟩ := hU
    exact ⟨v, hv, fun x hx y hy _ _ hxy => h x hx y hy hxy⟩
  · exact ⟨c, hc, hsc⟩

lemma bags (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Bags G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst hU
    refine ⟨0, fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; omega)
    intro K hK hKne
    exact absurd (Finset.subset_empty.mp hK) hKne.ne_empty
  obtain ⟨v, hvU, hsv⟩ := simp_exists G hG hU
  obtain ⟨L, bag, hsub, hne, hcl, hcov, hinc, hrip⟩ := ih (U.erase v) (Finset.erase_ssubset hvU)
  let N := (U.erase v).filter (fun z => G.Adj v z)
  have hvb : ∀ i < L, v ∉ bag i := fun i hi h => (Finset.mem_erase.mp (hsub i hi h)).1 rfl
  have hNU : N ⊆ U.erase v := Finset.filter_subset _ _
  have hvN : v ∉ N := fun h => (Finset.mem_erase.mp (hNU h)).1 rfl
  have hclN : Cl G (insert v N) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp hy).2
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_filter.mp hx).2.symm
      · exact hsv x (Finset.mem_erase.mp (hNU hx)).2 y (Finset.mem_erase.mp (hNU hy)).2
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have hKv : ∀ K ⊆ U, Cl G K → v ∈ K → K ⊆ insert v N := by
    intro K hK hKc hvK z hz
    by_cases hzv : z = v
    · rw [hzv]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzv, hK hz⟩, hKc v hvK z hz (Ne.symm hzv)⟩)
  have hKnv : ∀ K ⊆ U, K.Nonempty → Cl G K → v ∉ K → ∃ i < L, K ⊆ bag i := by
    intro K hK hKne hKc hvK
    exact hcov K (fun z hz => Finset.mem_erase.mpr ⟨fun h => hvK (h ▸ hz), hK hz⟩) hKne hKc
  by_cases hA : ∃ j < L, bag j = N
  · obtain ⟨j, hjL, hjN⟩ := hA
    refine ⟨L, fun i => if i = j then insert v (bag i) else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU ((hsub i hi).trans (Finset.erase_subset _ _))
      · exact (hsub i hi).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i hi
    · intro i hi
      split_ifs with h
      · subst h; rw [hjN]; exact hclN
      · exact hcl i hi
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · refine ⟨j, hjL, ?_⟩
        simp only [if_true]; rw [hjN]; exact hKv K hK hKc hvK
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        refine ⟨i, hi, ?_⟩
        split_ifs
        · exact hKi.trans (Finset.subset_insert _ _)
        · exact hKi
    · intro i hi k hk hik
      have hb : ∀ t < L, bag t ⊆ (if t = j then insert v (bag t) else bag t) := by
        intro t _; split_ifs
        · exact Finset.subset_insert _ _
        · exact le_refl _
      by_cases hij : i = j
      · subst hij
        simp only [if_true, show k ≠ i from Ne.symm hik, if_false]
        intro h; exact hvb k hk (h (Finset.mem_insert_self _ _))
      · simp only [hij, if_false]
        intro h
        by_cases hkj : k = j
        · subst hkj
          simp only [if_true] at h
          apply hinc i hi k hk hik
          intro z hz
          rcases Finset.mem_insert.mp (h hz) with rfl | h'
          · exact absurd hz (hvb i hi)
          · exact h'
        · simp only [hkj, if_false] at h
          exact hinc i hi k hk hik h
    · intro i hi hi0
      obtain ⟨j', hj', hrip'⟩ := hrip i hi hi0
      refine ⟨j', hj', ?_⟩
      intro k hk z hz
      have hz' : z ∈ bag i ∩ bag k := by
        rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
        have h1' : z ∈ bag i ∨ z = v := by
          split_ifs at h1
          · rcases Finset.mem_insert.mp h1 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h1
        have h2' : z ∈ bag k ∨ z = v := by
          split_ifs at h2
          · rcases Finset.mem_insert.mp h2 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h2
        rcases h1' with h1' | rfl
        · rcases h2' with h2' | rfl
          · exact Finset.mem_inter.mpr ⟨h1', h2'⟩
          · exact absurd h1' (hvb i hi)
        · exfalso
          have hki : k ≠ i := by omega
          by_cases hij : i = j
          · subst hij
            simp only [hki, if_false] at h2
            exact hvb k (by omega) h2
          · simp only [hij, if_false] at h1
            exact hvb i hi h1
      have := hrip' k hk hz'
      split_ifs
      · exact Finset.mem_insert_of_mem this
      · exact this
  · push Not at hA
    refine ⟨L + 1, fun i => if i = L then insert v N else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU (hNU.trans (Finset.erase_subset _ _))
      · exact (hsub i (by omega)).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i (by omega)
    · intro i hi
      split_ifs
      · exact hclN
      · exact hcl i (by omega)
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · exact ⟨L, by omega, by simp only [if_true]; exact hKv K hK hKc hvK⟩
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        exact ⟨i, by omega, by simp only [show i ≠ L by omega, if_false]; exact hKi⟩
    · intro i hi k hk hik
      by_cases hiL : i = L
      · subst hiL
        simp only [if_true, show k ≠ i by omega, if_false]
        intro h; exact hvb k (by omega) (h (Finset.mem_insert_self _ _))
      · simp only [hiL, if_false]
        by_cases hkL : k = L
        · subst hkL
          simp only [if_true]
          intro h
          have hiN : bag i ⊆ N := by
            intro z hz
            rcases Finset.mem_insert.mp (h hz) with rfl | h'
            · exact absurd hz (hvb i (by omega))
            · exact h'
          obtain ⟨z, hz⟩ := hne i (by omega)
          obtain ⟨j', hj', hNj⟩ := hcov N (hNU) ⟨z, hiN hz⟩ (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          by_cases hij' : i = j'
          · subst hij'
            exact hA i hj' (Finset.Subset.antisymm hiN hNj)
          · exact hinc i (by omega) j' hj' hij' (hiN.trans hNj)
        · simp only [hkL, if_false]
          exact hinc i (by omega) k (by omega) hik
    · intro i hi hi0
      by_cases hiL : i = L
      · subst hiL
        rcases N.eq_empty_or_nonempty with hN0 | hN0
        · refine ⟨0, hi0, ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, if_false, hN0] at hz
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          have hzv : z = v := by simpa using h1
          rw [hzv] at h2
          exact absurd h2 (hvb k (by omega))
        · obtain ⟨j', hj', hNj⟩ := hcov N (hNU) hN0 (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          refine ⟨j', hj', ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, show j' ≠ i by omega, if_false] at hz ⊢
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1
          · exact absurd h2 (hvb k (by omega))
          · exact hNj h1
      · obtain ⟨j', hj', hrip'⟩ := hrip i (by omega) hi0
        refine ⟨j', hj', ?_⟩
        intro k hk
        simp only [hiL, show k ≠ L by omega, show j' ≠ L by omega, if_false]
        exact hrip' k hk

theorem final {n : ℕ} (G : SimpleGraph (Fin n)) (hne : G ≠ ⊤)
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) :
    ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) := by
  obtain ⟨L, bag, -, -, hcl, hcov, hinc, hrip⟩ := bags G hG Finset.univ
  have hxy : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    apply hne
    ext x y
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h' => G.ne_of_adj h', h x y⟩
  have hsing : ∀ x : Fin n, ∃ i < L, x ∈ bag i := by
    intro x
    obtain ⟨i, hi, h⟩ := hcov {x} (Finset.subset_univ _) (Finset.singleton_nonempty _)
      (by intro a ha b hb hab; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact absurd rfl hab)
    exact ⟨i, hi, h (Finset.mem_singleton_self _)⟩
  have hL : 2 ≤ L := by
    obtain ⟨x, y, hxy, hnadj⟩ := hxy
    obtain ⟨i, hi, hxi⟩ := hsing x
    obtain ⟨j, hj, hyj⟩ := hsing y
    by_contra h
    have : i = j := by omega
    subst this
    exact hnadj (hcl i hi x hxi y hyj hxy)
  refine ⟨L - 2, fun i => bag i.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx y hy hxy
    exact hcl i.val (by omega) x hx y hy hxy
  · intro x y hadj
    obtain ⟨i, hi, h⟩ := hcov {x, y} (Finset.subset_univ _) (Finset.insert_nonempty _ _) (by
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab)
    exact ⟨⟨i, by omega⟩, h (by simp), h (by simp)⟩
  · intro x
    obtain ⟨i, hi, h⟩ := hsing x
    exact ⟨⟨i, by omega⟩, h⟩
  · intro i j hij
    exact hinc i.val (by omega) j.val (by omega) (fun h => hij (Fin.ext h))
  · intro i hi
    obtain ⟨j, hj, h⟩ := hrip i.val (by omega) hi
    refine ⟨⟨j, by omega⟩, Fin.mk_lt_of_lt_val hj, ?_⟩
    intro k hk z hz
    have h2 := @h k.val hk z
    simp only [Finset.mem_inter] at h2 hz
    exact h2 hz

end ChordalAux

theorem result : OMA.R_arxiv_2603_05100_R1.H2 := by
  intro n G hne hch
  exact ChordalAux.final G hne hch

end Child1

-- Adapted from proofs/arxiv-2603.05100.R1.H3.lean.
namespace Child2

/-!
# No minimally tough noncomplete chordal graph above toughness one

This proves the remaining case of the question of Dallard, Fernández, Katona, Milanič
and Varga. In fact the extra induced-subgraph hypotheses in H3 are not needed.

The argument uses a rooted clique tree (Q1–Q3). An edge between two vertices of
a leaf separator has to be critical. In its critical cut, only those two vertices
survive anywhere in their combined neighborhoods (Q4–Q6); in particular, distinct
leaf separators are disjoint. The low range through t = 2 can now be discarded (Q7).

We attach to each bag a nonnegative weight: the cost of requiring that whole bag
to be removed, after conditioning on removal of its parent separator. The
conditional optimal gains are supermodular in the surviving separator vertices
(D0–D2). A critical pair bounds the weight of its combined footprint by 2t+2
strictly (D3).

Each leaf charges a path up to the highest introduction of one of its separator
vertices. A shared node is charged at half weight per path. Restoring two anchors
above the last positive private node saves at least two units after accounting for
off-path branches by supermodularity (P0–P2). Counting these charges in a minimal
subtree where at most one support vertex escapes gives the contradiction (B0–B2).

The clique ordering and elementary component comparisons below are reused from
the already merged sibling proofs. Source links precede those declarations.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dae5860b0954d854a5aa88146a2d00a9d18acde7/proofs/arxiv-2603.05100.R1.H2.lean (via LTS Wiki)
-- Merged in #221700 by wqty123, adapted from #187476 by claudevsmith-coder (Apache-2.0).

namespace ChordalAux

open Classical

variable {V : Type} (G : SimpleGraph V)

def RX (X : Finset V) (u w : V) : Prop := G.Adj u w ∧ u ∈ X ∧ w ∈ X

lemma rtg_symm {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) :
    Relation.ReflTransGen (RX G X) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.1.symm, hst.2.2, hst.2.1⟩ ih

lemma rtg_mem {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    w ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hst _ => exact hst.2.2

lemma rtg_path {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    ∃ (r : ℕ) (p : ℕ → V), p 0 = u ∧ p r = w ∧ (∀ i ≤ r, p i ∈ X) ∧
      ∀ i < r, G.Adj (p i) (p (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail c d _ hst ih =>
    obtain ⟨r, p, h0, hr, hX, hadj⟩ := ih
    refine ⟨r+1, fun i => if i ≤ r then p i else d, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases h : i ≤ r
      · simp only [h, if_true]; exact hX i h
      · simp only [h, if_false]; exact hst.2.2
    · intro i hi
      by_cases h : i + 1 ≤ r
      · simp only [h, if_true, show i ≤ r by omega]; exact hadj i (by omega)
      · have : i = r := by omega
        subst this
        simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [hr]; exact hst.1

def IsPathIn (X : Finset V) (x y : V) (r : ℕ) (p : ℕ → V) : Prop :=
  p 0 = x ∧ p r = y ∧ (∀ i < r, G.Adj (p i) (p (i+1))) ∧ ∀ i, 0 < i → i < r → p i ∈ X

lemma short_adj {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ r) (h : G.Adj (p i) (p j)) :
    IsPathIn G X x y (r - (j - i - 1)) (fun t => if t ≤ i then p t else p (t + (j - i - 1))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp only [show ¬ r - (j - i - 1) ≤ i by omega, if_false]
    rw [show r - (j - i - 1) + (j - i - 1) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t - 1) = j by omega]; exact h
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma short_eq {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ r) (h : p i = p j) :
    IsPathIn G X x y (r - (j - i)) (fun t => if t ≤ i then p t else p (t + (j - i))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases hc : r - (j - i) ≤ i
    · simp only [hc, if_true]
      have : r - (j - i) = i := by omega
      rw [this, h, show j = r by omega, hr]
    · simp only [hc, if_false]
      rw [show r - (j - i) + (j - i) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t) = j + 1 by omega, h]; exact hadj j (by omega)
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma sub_val_eq {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (k - b + a) % k = if b ≤ a then a - b else k - b + a := by
  split_ifs with h
  · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma no_cycle
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (k : ℕ) (hk : 4 ≤ k) (g : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → g i = g j → i = j)
    (hadj : ∀ i j, i < k → j < k → (G.Adj (g i) (g j) ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)))) : False := by
  have e : SimpleGraph.cycleGraph k ↪g G :=
    { toFun := fun a => g a.val
      inj' := fun a b hab => Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
      map_rel_iff' := by
        intro a b
        show G.Adj (g a.val) (g b.val) ↔ _
        rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub,
          sub_val_eq a.isLt b.isLt, sub_val_eq b.isLt a.isLt]
        rw [hadj a.val b.val a.isLt b.isLt]
        have := a.isLt; have := b.isLt
        split_ifs <;> omega }
  exact (hG k hk).false e

/-- vertices of `U` outside the closed neighbourhood of `b` -/
noncomputable def Xs (U : Finset V) (b : V) : Finset V := U.filter (fun z => z ≠ b ∧ ¬ G.Adj b z)

noncomputable def Cs (U : Finset V) (a b : V) : Finset V :=
  (Xs G U b).filter (fun z => Relation.ReflTransGen (RX G (Xs G U b)) a z)

noncomputable def Ss (U : Finset V) (a b : V) : Finset V :=
  U.filter (fun s => G.Adj b s ∧ ∃ c ∈ Cs G U a b, G.Adj s c)

lemma rtg_to_C {U : Finset V} {a b z : V} (_ha : a ∈ Xs G U b)
    (h : Relation.ReflTransGen (RX G (Xs G U b)) a z) :
    Relation.ReflTransGen (RX G (Cs G U a b)) a z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hac hst ih =>
    refine Relation.ReflTransGen.tail ih ⟨hst.1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.1, hac⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.2, Relation.ReflTransGen.tail hac hst⟩

lemma C_conn {U : Finset V} {a b x y : V} (ha : a ∈ Xs G U b) (hx : x ∈ Cs G U a b)
    (hy : y ∈ Cs G U a b) : Relation.ReflTransGen (RX G (Cs G U a b)) x y :=
  (rtg_symm G (rtg_to_C G ha (Finset.mem_filter.mp hx).2)).trans
    (rtg_to_C G ha (Finset.mem_filter.mp hy).2)

lemma S_clique
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} {a b : V} (ha : a ∈ Xs G U b) :
    ∀ x ∈ Ss G U a b, ∀ y ∈ Ss G U a b, x ≠ y → G.Adj x y := by
  intro x hx y hy hne
  by_contra hxy
  obtain ⟨-, hbx, x', hx'C, hxx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hby, y', hy'C, hyy'⟩ := Finset.mem_filter.mp hy
  obtain ⟨s, q, hq0, hqs, hqC, hqadj⟩ :=
    rtg_path G (C_conn G ha hx'C hy'C) hx'C
  have hex : ∃ r, ∃ p, IsPathIn G (Cs G U a b) x y r p := by
    refine ⟨s + 2, fun i => if i = 0 then x else if i ≤ s + 1 then q (i - 1) else y,
      ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [hq0, hxx']
      · by_cases h1 : i + 1 ≤ s + 1
        · simp only [h0, if_false, show i + 1 ≠ 0 by omega, h1, if_true,
            show i ≤ s + 1 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]; exact hqadj _ (by omega)
        · have : i = s + 1 := by omega
          subst this
          simp only [h0, if_false, le_refl, if_true, show s + 1 + 1 ≠ 0 by omega,
            show ¬ s + 1 + 1 ≤ s + 1 by omega]
          rw [show s + 1 - 1 = s by omega, hqs]; exact hyy'.symm
    · intro i hi0 hi
      simp only [show i ≠ 0 by omega, show i ≤ s + 1 by omega, if_true, if_false]
      exact hqC _ (by omega)
  classical
  obtain ⟨r, p, hp, hmin⟩ : ∃ r p, IsPathIn G (Cs G U a b) x y r p ∧
      ∀ m, (∃ p, IsPathIn G (Cs G U a b) x y m p) → r ≤ m :=
    ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec,
      fun m hm => Nat.find_min' hex hm⟩
  have hp' := hp
  obtain ⟨h0, hr, hadj, hin⟩ := hp'
  have hr2 : 2 ≤ r := by
    by_contra hlt
    rcases (show r = 0 ∨ r = 1 by omega) with h | h
    · apply hne; rw [← h0, ← hr, h]
    · apply hxy; rw [← h0, ← hr, h]; exact hadj 0 (by omega)
  have M1 : ∀ i j, i + 2 ≤ j → j ≤ r → ¬ G.Adj (p i) (p j) := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_adj G hp hij hj h⟩
    omega
  have M2 : ∀ i j, i < j → j ≤ r → p i ≠ p j := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_eq G hp hij hj h⟩
    omega
  have hinX : ∀ i, 0 < i → i < r → p i ≠ b ∧ ¬ G.Adj b (p i) := by
    intro i h1 h2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hin i h1 h2)).1).2
    exact this
  have hpb : ∀ i, i ≤ r → (G.Adj (p i) b ↔ (i = 0 ∨ i = r)) := by
    intro i hi
    constructor
    · intro h
      by_contra hc
      exact (hinX i (by omega) (by omega)).2 h.symm
    · rintro (h | h)
      · subst h; rw [h0]; exact hbx.symm
      · subst h; rw [hr]; exact hby.symm
  have hpb' : ∀ i, i ≤ r → p i ≠ b := by
    intro i hi h
    rcases (show i = 0 ∨ i = r ∨ (0 < i ∧ i < r) by omega) with h' | h' | h'
    · subst h'; rw [h0] at h; subst h; exact G.irrefl hbx
    · subst h'; rw [hr] at h; subst h; exact G.irrefl hby
    · exact (hinX i h'.1 h'.2).1 h
  have hpp : ∀ i j, i ≤ r → j ≤ r → (G.Adj (p i) (p j) ↔ (j = i + 1 ∨ i = j + 1)) := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hc
      rcases (show i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j by omega) with h' | h' | h'
      · exact M1 i j h' hj h
      · exact M1 j i h' hi h.symm
      · subst h'; exact G.irrefl h
    · rintro (h | h)
      · subst h; exact hadj i (by omega)
      · subst h; exact (hadj j (by omega)).symm
  apply no_cycle G hG (r + 2) (by omega) (fun i => if i ≤ r then p i else b)
  · intro i j hi hj hij
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false] at hij
    · by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact M2 i j h h2 hij
      · exact M2 j i h h1 hij.symm
    · exact absurd hij (hpb' i h1)
    · exact absurd hij.symm (hpb' j h2)
    · omega
  · intro i j hi hj
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false]
    · rw [hpp i j h1 h2]; omega
    · rw [hpb i h1]; omega
    · rw [G.adj_comm, hpb j h2]; omega
    · simp only [SimpleGraph.irrefl, false_iff]; omega

def Simp (U : Finset V) (v : V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

def Dirac (U : Finset V) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) ∨
    ∃ c ∈ U, ∃ d ∈ U, c ≠ d ∧ ¬ G.Adj c d ∧ Simp G U c ∧ Simp G U d

lemma pick {K S U : Finset V} {k0 : V} (hk0 : k0 ∈ K)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hcl : ∀ c ∈ K, ∀ w ∈ U, G.Adj c w → w ∈ K ∨ w ∈ S)
    (hD : Dirac G (K ∪ S)) : ∃ c ∈ K, Simp G U c := by
  have transfer : ∀ c ∈ K, Simp G (K ∪ S) c → Simp G U c := by
    intro c hc hs x hx y hy hcx hcy hxy
    exact hs x (Finset.mem_union.mpr (hcl c hc x hx hcx)) y
      (Finset.mem_union.mpr (hcl c hc y hy hcy)) hcx hcy hxy
  rcases hD with hcomp | ⟨c, hc, d, hd, hcd, hnadj, hsc, hsd⟩
  · refine ⟨k0, hk0, ?_⟩
    intro x hx y hy hcx hcy hxy
    exact hcomp x (Finset.mem_union.mpr (hcl k0 hk0 x hx hcx)) y
      (Finset.mem_union.mpr (hcl k0 hk0 y hy hcy)) hxy
  · by_cases hcK : c ∈ K
    · exact ⟨c, hcK, transfer c hcK hsc⟩
    · by_cases hdK : d ∈ K
      · exact ⟨d, hdK, transfer d hdK hsd⟩
      · exfalso
        have hcS : c ∈ S := by
          rcases Finset.mem_union.mp hc with h | h
          · exact absurd h hcK
          · exact h
        have hdS : d ∈ S := by
          rcases Finset.mem_union.mp hd with h | h
          · exact absurd h hdK
          · exact h
        exact hnadj (hS c hcS d hdS hcd)

noncomputable def Ds (U : Finset V) (a b : V) : Finset V :=
  (U \ Ss G U a b).filter (fun z => Relation.ReflTransGen (RX G (U \ Ss G U a b)) b z)

lemma dirac (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Dirac G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hcomp : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y
  · exact Or.inl hcomp
  right
  push Not at hcomp
  obtain ⟨a, haU, b, hbU, hab, hnab⟩ := hcomp
  have haX : a ∈ Xs G U b := Finset.mem_filter.mpr ⟨haU, hab, fun h => hnab h.symm⟩
  have haC : a ∈ Cs G U a b := Finset.mem_filter.mpr ⟨haX, Relation.ReflTransGen.refl⟩
  have hXU : Xs G U b ⊆ U := Finset.filter_subset _ _
  have hCX : Cs G U a b ⊆ Xs G U b := Finset.filter_subset _ _
  have hSU : Ss G U a b ⊆ U := Finset.filter_subset _ _
  have hDU : Ds G U a b ⊆ U := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hbD : b ∈ Ds G U a b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbU, ?_⟩, Relation.ReflTransGen.refl⟩
    intro h; exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hbC : b ∉ Cs G U a b := fun h => (Finset.mem_filter.mp (hCX h)).2.1 rfl
  have hS := S_clique G hG haX
  -- closure of C
  have hclC : ∀ c ∈ Cs G U a b, ∀ w ∈ U, G.Adj c w → w ∈ Cs G U a b ∨ w ∈ Ss G U a b := by
    intro c hc w hw hcw
    have hcX := hCX hc
    by_cases hwX : w ∈ Xs G U b
    · left
      exact Finset.mem_filter.mpr ⟨hwX,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hc).2 ⟨hcw, hcX, hwX⟩⟩
    · right
      have hwb : w ≠ b := by
        rintro rfl; exact (Finset.mem_filter.mp hcX).2.2 hcw.symm
      have hbw : G.Adj b w := by
        by_contra h; exact hwX (Finset.mem_filter.mpr ⟨hw, hwb, h⟩)
      exact Finset.mem_filter.mpr ⟨hw, hbw, c, hc, hcw.symm⟩
  -- D avoids C
  have hDC : ∀ z ∈ Ds G U a b, z ∉ Cs G U a b := by
    intro z hz
    have hr := (Finset.mem_filter.mp hz).2
    induction hr with
    | refl => exact hbC
    | @tail c d _ hst ih =>
      intro hdC
      apply ih
      · exact Finset.mem_filter.mpr ⟨hst.2.1, by assumption⟩
      · rcases hclC d hdC c (Finset.mem_sdiff.mp hst.2.1).1 hst.1.symm with h | h
        · exact h
        · exact absurd h (Finset.mem_sdiff.mp hst.2.1).2
  have hclD : ∀ d ∈ Ds G U a b, ∀ w ∈ U, G.Adj d w → w ∈ Ds G U a b ∨ w ∈ Ss G U a b := by
    intro d hd w hw hdw
    by_cases hwS : w ∈ Ss G U a b
    · exact Or.inr hwS
    · left
      have hdY := (Finset.mem_filter.mp hd).1
      have hwY : w ∈ U \ Ss G U a b := Finset.mem_sdiff.mpr ⟨hw, hwS⟩
      exact Finset.mem_filter.mpr ⟨hwY,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hd).2 ⟨hdw, hdY, hwY⟩⟩
  have hDS : ∀ z ∈ Ds G U a b, z ∉ Ss G U a b := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
  have hlt1 : Cs G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset (hCX.trans hXU) hSU)]
    refine ⟨b, hbU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hbC h
    · exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hlt2 : Ds G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset hDU hSU)]
    refine ⟨a, haU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hDC a h haC
    · exact hnab (Finset.mem_filter.mp h).2.1.symm
  obtain ⟨c, hc, hsc⟩ := pick G haC hS hclC (ih _ hlt1)
  obtain ⟨d, hd, hsd⟩ := pick G hbD hS hclD (ih _ hlt2)
  refine ⟨c, hXU (hCX hc), d, hDU hd, ?_, ?_, hsc, hsd⟩
  · rintro rfl; exact hDC c hd hc
  · intro h
    rcases hclC c hc d (hDU hd) h with h' | h'
    · exact hDC d hd h'
    · exact hDS d hd h'

def Cl (K : Finset V) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y

def Bags (U : Finset V) : Prop := ∃ (L : ℕ) (bag : ℕ → Finset V),
  (∀ i < L, bag i ⊆ U) ∧ (∀ i < L, (bag i).Nonempty) ∧ (∀ i < L, Cl G (bag i)) ∧
  (∀ K ⊆ U, K.Nonempty → Cl G K → ∃ i < L, K ⊆ bag i) ∧
  (∀ i < L, ∀ j < L, i ≠ j → ¬ bag i ⊆ bag j) ∧
  (∀ i < L, 0 < i → ∃ j < i, ∀ k < i, bag i ∩ bag k ⊆ bag j)

lemma simp_exists (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} (hU : U.Nonempty) : ∃ v ∈ U, Simp G U v := by
  rcases dirac G hG U with h | ⟨c, hc, _, _, _, _, hsc, _⟩
  · obtain ⟨v, hv⟩ := hU
    exact ⟨v, hv, fun x hx y hy _ _ hxy => h x hx y hy hxy⟩
  · exact ⟨c, hc, hsc⟩

lemma bags (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Bags G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst hU
    refine ⟨0, fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; omega)
    intro K hK hKne
    exact absurd (Finset.subset_empty.mp hK) hKne.ne_empty
  obtain ⟨v, hvU, hsv⟩ := simp_exists G hG hU
  obtain ⟨L, bag, hsub, hne, hcl, hcov, hinc, hrip⟩ := ih (U.erase v) (Finset.erase_ssubset hvU)
  let N := (U.erase v).filter (fun z => G.Adj v z)
  have hvb : ∀ i < L, v ∉ bag i := fun i hi h => (Finset.mem_erase.mp (hsub i hi h)).1 rfl
  have hNU : N ⊆ U.erase v := Finset.filter_subset _ _
  have hvN : v ∉ N := fun h => (Finset.mem_erase.mp (hNU h)).1 rfl
  have hclN : Cl G (insert v N) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp hy).2
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_filter.mp hx).2.symm
      · exact hsv x (Finset.mem_erase.mp (hNU hx)).2 y (Finset.mem_erase.mp (hNU hy)).2
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have hKv : ∀ K ⊆ U, Cl G K → v ∈ K → K ⊆ insert v N := by
    intro K hK hKc hvK z hz
    by_cases hzv : z = v
    · rw [hzv]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzv, hK hz⟩, hKc v hvK z hz (Ne.symm hzv)⟩)
  have hKnv : ∀ K ⊆ U, K.Nonempty → Cl G K → v ∉ K → ∃ i < L, K ⊆ bag i := by
    intro K hK hKne hKc hvK
    exact hcov K (fun z hz => Finset.mem_erase.mpr ⟨fun h => hvK (h ▸ hz), hK hz⟩) hKne hKc
  by_cases hA : ∃ j < L, bag j = N
  · obtain ⟨j, hjL, hjN⟩ := hA
    refine ⟨L, fun i => if i = j then insert v (bag i) else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU ((hsub i hi).trans (Finset.erase_subset _ _))
      · exact (hsub i hi).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i hi
    · intro i hi
      split_ifs with h
      · subst h; rw [hjN]; exact hclN
      · exact hcl i hi
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · refine ⟨j, hjL, ?_⟩
        simp only [if_true]; rw [hjN]; exact hKv K hK hKc hvK
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        refine ⟨i, hi, ?_⟩
        split_ifs
        · exact hKi.trans (Finset.subset_insert _ _)
        · exact hKi
    · intro i hi k hk hik
      have hb : ∀ t < L, bag t ⊆ (if t = j then insert v (bag t) else bag t) := by
        intro t _; split_ifs
        · exact Finset.subset_insert _ _
        · exact le_refl _
      by_cases hij : i = j
      · subst hij
        simp only [if_true, show k ≠ i from Ne.symm hik, if_false]
        intro h; exact hvb k hk (h (Finset.mem_insert_self _ _))
      · simp only [hij, if_false]
        intro h
        by_cases hkj : k = j
        · subst hkj
          simp only [if_true] at h
          apply hinc i hi k hk hik
          intro z hz
          rcases Finset.mem_insert.mp (h hz) with rfl | h'
          · exact absurd hz (hvb i hi)
          · exact h'
        · simp only [hkj, if_false] at h
          exact hinc i hi k hk hik h
    · intro i hi hi0
      obtain ⟨j', hj', hrip'⟩ := hrip i hi hi0
      refine ⟨j', hj', ?_⟩
      intro k hk z hz
      have hz' : z ∈ bag i ∩ bag k := by
        rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
        have h1' : z ∈ bag i ∨ z = v := by
          split_ifs at h1
          · rcases Finset.mem_insert.mp h1 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h1
        have h2' : z ∈ bag k ∨ z = v := by
          split_ifs at h2
          · rcases Finset.mem_insert.mp h2 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h2
        rcases h1' with h1' | rfl
        · rcases h2' with h2' | rfl
          · exact Finset.mem_inter.mpr ⟨h1', h2'⟩
          · exact absurd h1' (hvb i hi)
        · exfalso
          have hki : k ≠ i := by omega
          by_cases hij : i = j
          · subst hij
            simp only [hki, if_false] at h2
            exact hvb k (by omega) h2
          · simp only [hij, if_false] at h1
            exact hvb i hi h1
      have := hrip' k hk hz'
      split_ifs
      · exact Finset.mem_insert_of_mem this
      · exact this
  · push Not at hA
    refine ⟨L + 1, fun i => if i = L then insert v N else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU (hNU.trans (Finset.erase_subset _ _))
      · exact (hsub i (by omega)).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i (by omega)
    · intro i hi
      split_ifs
      · exact hclN
      · exact hcl i (by omega)
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · exact ⟨L, by omega, by simp only [if_true]; exact hKv K hK hKc hvK⟩
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        exact ⟨i, by omega, by simp only [show i ≠ L by omega, if_false]; exact hKi⟩
    · intro i hi k hk hik
      by_cases hiL : i = L
      · subst hiL
        simp only [if_true, show k ≠ i by omega, if_false]
        intro h; exact hvb k (by omega) (h (Finset.mem_insert_self _ _))
      · simp only [hiL, if_false]
        by_cases hkL : k = L
        · subst hkL
          simp only [if_true]
          intro h
          have hiN : bag i ⊆ N := by
            intro z hz
            rcases Finset.mem_insert.mp (h hz) with rfl | h'
            · exact absurd hz (hvb i (by omega))
            · exact h'
          obtain ⟨z, hz⟩ := hne i (by omega)
          obtain ⟨j', hj', hNj⟩ := hcov N (hNU) ⟨z, hiN hz⟩ (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          by_cases hij' : i = j'
          · subst hij'
            exact hA i hj' (Finset.Subset.antisymm hiN hNj)
          · exact hinc i (by omega) j' hj' hij' (hiN.trans hNj)
        · simp only [hkL, if_false]
          exact hinc i (by omega) k (by omega) hik
    · intro i hi hi0
      by_cases hiL : i = L
      · subst hiL
        rcases N.eq_empty_or_nonempty with hN0 | hN0
        · refine ⟨0, hi0, ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, if_false, hN0] at hz
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          have hzv : z = v := by simpa using h1
          rw [hzv] at h2
          exact absurd h2 (hvb k (by omega))
        · obtain ⟨j', hj', hNj⟩ := hcov N (hNU) hN0 (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          refine ⟨j', hj', ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, show j' ≠ i by omega, if_false] at hz ⊢
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1
          · exact absurd h2 (hvb k (by omega))
          · exact hNj h1
      · obtain ⟨j', hj', hrip'⟩ := hrip i (by omega) hi0
        refine ⟨j', hj', ?_⟩
        intro k hk
        simp only [hiL, show k ≠ L by omega, show j' ≠ L by omega, if_false]
        exact hrip' k hk

theorem final {n : ℕ} (G : SimpleGraph (Fin n)) (hne : G ≠ ⊤)
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) :
    ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) := by
  obtain ⟨L, bag, -, -, hcl, hcov, hinc, hrip⟩ := bags G hG Finset.univ
  have hxy : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    apply hne
    ext x y
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h' => G.ne_of_adj h', h x y⟩
  have hsing : ∀ x : Fin n, ∃ i < L, x ∈ bag i := by
    intro x
    obtain ⟨i, hi, h⟩ := hcov {x} (Finset.subset_univ _) (Finset.singleton_nonempty _)
      (by intro a ha b hb hab; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact absurd rfl hab)
    exact ⟨i, hi, h (Finset.mem_singleton_self _)⟩
  have hL : 2 ≤ L := by
    obtain ⟨x, y, hxy, hnadj⟩ := hxy
    obtain ⟨i, hi, hxi⟩ := hsing x
    obtain ⟨j, hj, hyj⟩ := hsing y
    by_contra h
    have : i = j := by omega
    subst this
    exact hnadj (hcl i hi x hxi y hyj hxy)
  refine ⟨L - 2, fun i => bag i.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx y hy hxy
    exact hcl i.val (by omega) x hx y hy hxy
  · intro x y hadj
    obtain ⟨i, hi, h⟩ := hcov {x, y} (Finset.subset_univ _) (Finset.insert_nonempty _ _) (by
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab)
    exact ⟨⟨i, by omega⟩, h (by simp), h (by simp)⟩
  · intro x
    obtain ⟨i, hi, h⟩ := hsing x
    exact ⟨⟨i, by omega⟩, h⟩
  · intro i j hij
    exact hinc i.val (by omega) j.val (by omega) (fun h => hij (Fin.ext h))
  · intro i hi
    obtain ⟨j, hj, h⟩ := hrip i.val (by omega) hi
    refine ⟨⟨j, by omega⟩, Fin.mk_lt_of_lt_val hj, ?_⟩
    intro k hk z hz
    have h2 := @h k.val hk z
    simp only [Finset.mem_inter] at h2 hz
    exact h2 hz

end ChordalAux

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dae5860b0954d854a5aa88146a2d00a9d18acde7/proofs/arxiv-2603.05100.R1.H1.lean (via LTS Wiki)
-- Merged in #221723 by wqty123, adapted from #187120 by pmaster (Apache-2.0).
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

end OMA.Aux_2603_05100_H1

/-! ## Q1. The rooted running-intersection order -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree

abbrev Ix (m : ℕ) := Fin (m + 2)

/-- Rooted clique tree. New vertices at a node have not appeared in any previous bag. -/
structure Tr (n m : ℕ) where
  G : SimpleGraph (Fin n)
  t : ℚ
  ht : 1 < t
  mini : MinimallyTough G t
  C : Ix m → Finset (Fin n)
  cl : ∀ i, G.IsClique (C i : Set (Fin n))
  edges : ∀ x y, G.Adj x y → ∃ i, x ∈ C i ∧ y ∈ C i
  verts : ∀ x, ∃ i, x ∈ C i
  inc : ∀ i j, i ≠ j → ¬ C i ⊆ C j
  p : Ix m → Ix m
  pzero : p 0 = 0
  plt : ∀ i, i ≠ 0 → p i < i
  rip : ∀ i j, j < i → C i ∩ C j ⊆ C (p i)
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}

def Anc (i j : Ix m) : Prop := ∃ d : ℕ, T.p^[d] j = i
def sub (i : Ix m) := univ.filter (Anc T i)
def kids (i : Ix m) := univ.filter fun j => j ≠ 0 ∧ T.p j = i
def Leaf (i : Ix m) : Prop := kids T i = ∅
def R (i : Ix m) : Finset (Fin n) := if i = 0 then ∅ else T.C i ∩ T.C (T.p i)
def E (i : Ix m) : Finset (Fin n) := T.C i \ R T i

lemma ple (i : Ix m) : T.p i ≤ i := by
  by_cases h : i = 0
  · rw [h,T.pzero]
  · exact (T.plt i h).le

@[simp] lemma msub : j ∈ sub T i ↔ Anc T i j := by simp [sub]
@[simp] lemma mkids : j ∈ kids T i ↔ j ≠ 0 ∧ T.p j = i := by simp [kids]
@[simp] lemma aref (i : Ix m) : Anc T i i := ⟨0,rfl⟩
lemma apar (i : Ix m) : Anc T (T.p i) i := ⟨1,rfl⟩

lemma astep (h : Anc T i j) (hn : i ≠ j) : Anc T i (T.p j) := by
  obtain ⟨d,hd⟩ := h
  cases d with
  | zero => exact (hn hd.symm).elim
  | succ d => exact ⟨d,hd⟩

lemma atr (a : Anc T i j) (b : Anc T j k) : Anc T i k := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  exact ⟨s+t,by rw [Function.iterate_add_apply,ht,hs]⟩

lemma ale (h : Anc T i j) : i ≤ j := by
  obtain ⟨d,rfl⟩ := h
  induction d generalizing j with
  | zero => exact le_rfl
  | succ d ih => exact (@ih (T.p j)).trans (ple T j)

lemma acmp (a : Anc T i k) (b : Anc T j k) (h : i ≤ j) : Anc T i j := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  by_cases g : t ≤ s
  · refine ⟨s-t,?_⟩
    rw [← ht,← Function.iterate_add_apply,Nat.sub_add_cancel g,hs]
  · have ht' : Anc T j i := ⟨t-s,by
      rw [← hs,← Function.iterate_add_apply,Nat.sub_add_cancel (le_of_not_ge g),ht]⟩
    rw [le_antisymm h (ale T ht')]; exact aref T j

lemma azero (i : Ix m) : Anc T 0 i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i = 0
    · rw [h];exact aref T _
    exact atr T (ih _ (T.plt i h)) (apar T i)

lemma kidlt (h : j ∈ kids T i) : i < j := by
  obtain ⟨a,b⟩ := (mkids T).mp h
  exact b ▸ T.plt j a

lemma kidanc (h : j ∈ kids T i) : Anc T i j := by
  rw [← ((mkids T).mp h).2];exact apar T _

lemma kstep (h : j ∈ kids T i) (a : Anc T i k) (b : Anc T k j) : k = i ∨ k = j := by
  by_cases e : k = j
  · exact .inr e
  have g := astep T b e
  rw [((mkids T).mp h).2] at g
  exact .inl (le_antisymm (ale T g) (ale T a))

lemma akid (a : Anc T i k) (d : i ≠ k) : ∃ j ∈ kids T i, Anc T j k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have nk : k ≠ 0 := by
      intro h
      apply d
      exact le_antisymm (ale T a) (h ▸ Fin.zero_le _)
    by_cases h : T.p k = i
    · exact ⟨k,(mkids T).mpr ⟨nk,h⟩,aref T _⟩
    obtain ⟨j,hj,hjk⟩ := ih (T.p k) (T.plt k nk) (astep T a d) (Ne.symm h)
    exact ⟨j,hj,atr T hjk (apar T _)⟩

lemma kid_eq {l : Ix m} (h : j ∈ kids T i) (g : k ∈ kids T i)
    (a : Anc T j l) (b : Anc T k l) : j = k := by
  rcases le_total j k with hj|hk
  · exact (kstep T g (kidanc T h) (acmp T a b hj)).resolve_left (kidlt T h).ne'
  · exact ((kstep T h (kidanc T g) (acmp T b a hk)).resolve_left (kidlt T g).ne').symm

lemma leaf_end (hl : Leaf T i) (a : Anc T i j) : i = j := by
  by_contra d
  obtain ⟨k,hk,-⟩ := akid T a d
  rw [show kids T i = ∅ from hl] at hk
  exact notMem_empty _ hk

lemma root_internal : ¬ Leaf T 0 := by
  intro h
  exact (show (0 : Ix m) ≠ 1 by intro h1; have := congrArg Fin.val h1; simp at this) (leaf_end T h (azero T 1))

lemma revInd {P : Ix m → Prop} (step : ∀ i, (∀ j ∈ kids T i, P j) → P i) (i : Ix m) : P i := by
  induction i using WellFoundedGT.induction with
  | ind i ih => exact step i fun j hj => ih j (kidlt T hj)

lemma sub_sum {α : Type} [AddCommMonoid α] (i : Ix m) (f : Ix m → α) :
    ∑ j ∈ sub T i, f j = f i + ∑ j ∈ kids T i, ∑ k ∈ sub T j, f k := by
  have he : sub T i = insert i ((kids T i).biUnion (sub T)) := by
    ext k
    simp only [msub,mem_insert,mem_biUnion]
    constructor
    · intro h
      by_cases e : i = k
      · exact .inl e.symm
      exact .inr (akid T h e)
    · rintro (rfl|⟨j,hj,h⟩)
      · exact aref T _
      exact atr T (kidanc T hj) h
  have hn : i ∉ (kids T i).biUnion (sub T) := by
    intro h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    exact (kidlt T hj).not_ge (ale T ((msub T).mp h))
  rw [he, sum_insert hn, sum_biUnion]
  intro j hj k hk hjk
  apply disjoint_left.mpr
  exact fun _ a b => hjk (kid_eq T hj hk ((msub T).mp a) ((msub T).mp b))

lemma sub_zero : sub T 0 = univ := by ext j;simp [azero]

lemma leaf_sub (hl : Leaf T i) : sub T i = {i} := by
  ext k;rw [msub,mem_singleton]
  exact ⟨fun a => (leaf_end T hl a).symm,fun e => e.symm ▸ aref T _⟩

end ToughTree
end

/-! ## Q2. Introductions and separator geometry -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}

lemma rex : R T i ⊆ T.C i := by
  simp only [R];split
  · exact empty_subset _
  · exact inter_subset_left

lemma exC : E T i ⊆ T.C i := sdiff_subset
lemma rexp (i : Ix m) : R T i ⊆ T.C (T.p i) := by
  simp only [R];split
  · exact empty_subset _
  · exact inter_subset_right

lemma eir (i : Ix m) : E T i ∪ R T i = T.C i := sdiff_union_of_subset (rex T)
lemma Rkid (h : j ∈ kids T i) : R T j = T.C j ∩ T.C i := by
  obtain ⟨a,b⟩ := (mkids T).mp h
  simp [R,a,b]

lemma Eprev (hx : x ∈ E T i) (h : j < i) : x ∉ T.C j := by
  intro g
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  apply b
  rw [R, if_neg (by intro e; rw [e] at h;exact (Fin.zero_le _).not_gt h)]
  exact mem_inter.mpr ⟨a,T.rip i j h (mem_inter.mpr ⟨a,g⟩)⟩

lemma E_ne (i : Ix m) : (E T i).Nonempty := by
  by_contra h
  have ha : T.C i ⊆ R T i := by
    intro x hx
    by_contra hb
    exact h ⟨x,mem_sdiff.mpr ⟨hx,hb⟩⟩
  by_cases hi : i = 0
  · subst i
    have hh : (0 : Ix m) ≠ 1 := by intro eq;have := congrArg Fin.val eq;simp at this
    apply T.inc 0 1 hh
    exact ha.trans (by simp [R])
  exact T.inc i _ (T.plt _ hi).ne' (ha.trans (rexp T _))

lemma birthplace (x : Fin n) : ∃ i, x ∈ E T i := by
  obtain ⟨i,hi⟩ := T.verts x
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : x ∈ R T i
    · have hn : i ≠ 0 := by intro e;subst i;simp [R] at h
      exact ih _ (T.plt i hn) (rexp T _ h)
    exact ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩

def home (x : Fin n) : Ix m := (birthplace T x).choose

lemma hE (x : Fin n) : x ∈ E T (home T x) := (birthplace T x).choose_spec
lemma hC (x : Fin n) : x ∈ T.C (home T x) := exC T (hE T _)
lemma hle (h : x ∈ T.C i) : home T x ≤ i := le_of_not_gt fun g => Eprev T (hE T _) g h
@[simp] lemma mE : x ∈ E T i ↔ home T x = i := by
  constructor
  · intro h
    exact le_antisymm (hle T (exC T h)) (le_of_not_gt fun g => Eprev T h g (hC T _))
  · rintro rfl;exact hE T _

lemma mR : x ∈ R T i ↔ x ∈ T.C i ∧ home T x ≠ i := by
  constructor
  · intro h
    exact ⟨rex T h,fun hh => (mem_sdiff.mp ((mE T).mpr hh)).2 h⟩
  · rintro ⟨h,g⟩
    by_contra a
    exact g ((mE T).mp (mem_sdiff.mpr ⟨h,a⟩))

lemma hlt (h : x ∈ R T i) : home T x < i := lt_of_le_of_ne (hle T (rex T h)) ((mR T).mp h).2

lemma hanc (h : x ∈ T.C i) : Anc T (home T x) i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases d : home T x = i
    · rw [d];exact aref T _
    have hh := (mR T).mpr ⟨h,d⟩
    have hi : i ≠ 0 := by intro e;subst i;simp [R] at hh
    exact atr T (ih _ (T.plt i hi) (rexp T _ hh)) (apar T _)

lemma btw (hx : x ∈ T.C i) (a : Anc T j i) (b : home T x ≤ j) : x ∈ T.C j := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : j = i
    · rw [h];exact hx
    have hj : j < i := lt_of_le_of_ne (ale T a) h
    have hn : i ≠ 0 := by
      intro e; rw [e] at hj
      exact (Fin.zero_le _).not_gt hj
    exact ih _ (T.plt i hn) (rexp T _ ((mR T).mpr ⟨hx,(b.trans_lt hj).ne⟩))
      (astep T a h)

lemma R_ancestor (hx : x ∈ T.C i) (a : Anc T j i) (b : home T x < j) : x ∈ R T j :=
  (mR T).mpr ⟨btw T hx a b.le,b.ne⟩

lemma h_edge (h : T.G.Adj x y) (e : home T x ≤ home T y) : x ∈ T.C (home T y) := by
  obtain ⟨i,hx,hy⟩ := T.edges _ _ h
  exact btw T hx (hanc T hy) e

lemma leaf_nb (hl : Leaf T i) (hx : x ∈ E T i) (h : T.G.Adj x y) : y ∈ T.C i := by
  obtain ⟨j,a,b⟩ := T.edges _ _ h
  have h' := hanc T a
  rw [(mE T).mp hx] at h'
  rw [leaf_end T hl h'];exact b

lemma C_adj (hx : x ∈ T.C i) (hy : y ∈ T.C i) (h : x ≠ y) : T.G.Adj x y :=
  T.cl i hx hy h

def BV (i : Ix m) : Finset (Fin n) := univ.filter fun x => Anc T i (home T x)
@[simp] lemma mBV : x ∈ BV T i ↔ Anc T i (home T x) := by simp [BV]

lemma vert_bound (a : Anc T i j) (h : x ∈ T.C j) : x ∈ BV T i ∨ x ∈ R T i := by
  rcases lt_or_ge (home T x) i with hh|hh
  · exact .inr (R_ancestor T h a hh)
  exact .inl ((mBV T).mpr (acmp T a (hanc T h) hh))

lemma edge_bound (a : x ∈ BV T i) (h : T.G.Adj x y) : y ∈ BV T i ∨ y ∈ R T i := by
  obtain ⟨j,hx,hy⟩ := T.edges _ _ h
  exact vert_bound T (atr T ((mBV T).mp a) (hanc T hx)) hy

lemma outR (h : x ∈ R T i) : x ∉ BV T i :=
  fun g => (hlt T h).not_ge (ale T ((mBV T).mp g))

lemma BV_disj (i : Ix m) : Disjoint (BV T i) (R T i) :=
  disjoint_left.mpr fun _ a b => outR T b a

lemma new_kid (h : j ∈ kids T i) (a : x ∈ BV T j) : x ∉ T.C i :=
  fun g => (kidlt T h).not_ge ((ale T ((mBV T).mp a)).trans (hle T g))

lemma BV_sum (i : Ix m) (f : Fin n → ℚ) :
    ∑ j ∈ sub T i, ∑ x ∈ E T j, f x = ∑ x ∈ BV T i, f x := by
  have h : BV T i = (sub T i).biUnion (E T) := by
    ext x; simp [eq_comm]
  rw [h,sum_biUnion]
  intro j hj k hk e
  apply disjoint_left.mpr
  exact fun _ a b => e (((mE T).mp a).symm.trans ((mE T).mp b))

end ToughTree
end

/-! ## Q3. Count components by first surviving bags -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}

def hits (Z : Finset (Fin n)) (i : Ix m) : Prop :=
  Z ∩ R T i = ∅ ∧ (Z ∩ E T i).Nonempty

abbrev VG {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) :=
  G.induce (↑Z : Set (Fin n))

def cc {n : ℕ} (G : SimpleGraph (Fin n)) (Z : Finset (Fin n)) : ℕ :=
  Nat.card (VG G Z).ConnectedComponent

lemma cc_cpl {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    cc G Xᶜ = componentsAfterRemoving G X := by
  unfold cc VG componentsAfterRemoving
  rw [show (↑(Xᶜ) : Set (Fin n)) = (↑X : Set (Fin n))ᶜ by ext; simp]

lemma tc (Z : Finset (Fin n)) (h : 1 < cc T.G Z) :
    T.t * (cc T.G Z : ℚ) ≤ (Zᶜ.card : ℚ) := by
  have hh := T.mini.1 Zᶜ
  rw [←cc_cpl,compl_compl] at hh
  exact hh h

variable {Z : Finset (Fin n)}
lemma inB (d : Z ∩ R T i = ∅) {u v : (↑Z : Set (Fin n))}
    (hr : (VG T.G Z).Reachable u v) (hu : u.val ∈ BV T i) : v.val ∈ BV T i := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | @cons x y z h _ ih =>
    apply ih
    rcases edge_bound T hu h with a|b
    · exact a
    have hh : y.val ∈ Z ∩ R T i := mem_inter.mpr ⟨y.property,b⟩
    rw [d] at hh
    exact (notMem_empty _ hh).elim

lemma sep_card (hi : i ≠ 0) : 2 * T.t ≤ ((R T i).card : ℚ) := by
  let Z := (R T i)ᶜ
  obtain ⟨x,hx⟩ := E_ne T i
  obtain ⟨y,hy,hn⟩ := not_subset.mp (T.inc (T.p i) i (T.plt i hi).ne)
  have hxZ : x ∈ Z := mem_compl.mpr (mem_sdiff.mp hx).2
  have hyZ : y ∈ Z := mem_compl.mpr fun h => hn (rex T h)
  let a : (↑Z : Set (Fin n)) := ⟨x,hxZ⟩
  let b : (↑Z : Set (Fin n)) := ⟨y,hyZ⟩
  have g : (VG T.G Z).connectedComponentMk a ≠ (VG T.G Z).connectedComponentMk b := by
    intro e
    have hxi : a.val ∈ BV T i := by change x ∈ BV T i; simp [(mE T).mp hx]
    have hh : Z ∩ R T i = ∅ := by ext; simp [Z]
    have hby : y ∈ BV T i := inB T hh (SimpleGraph.ConnectedComponent.exact e) hxi
    exact (T.plt i hi).not_ge ((ale T ((mBV T).mp hby)).trans (hle T hy))
  have : Nontrivial (VG T.G Z).ConnectedComponent := ⟨_,_,g⟩
  have hc : 1 < cc T.G Z := by
    rw [cc,Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff_nontrivial.mpr this
  have bnd := tc T Z hc
  have e : Zᶜ = R T i := compl_compl _
  rw [e] at bnd
  have b2 : (2:ℚ) ≤ cc T.G Z := by exact_mod_cast (show 2 ≤ cc T.G Z from hc)
  nlinarith [T.ht]

lemma reach_same {a b : (↑Z : Set (Fin n))} (hx : a.val ∈ T.C i) (hy : b.val ∈ T.C i) :
    (VG T.G Z).Reachable a b := by
  by_cases h : a.val = b.val
  · rw [Subtype.ext h]
  exact SimpleGraph.Adj.reachable (G := VG T.G Z) (C_adj T hx hy h)

def ids (Z : Finset (Fin n)) := univ.filter (hits T Z)
def rep (Z : Finset (Fin n)) (a : ↥(ids T Z)) : (↑Z : Set (Fin n)) :=
  let h := ((mem_filter.mp a.property).2).2
  ⟨h.choose,(mem_inter.mp h.choose_spec).1⟩

lemma rep_mem (Z : Finset (Fin n)) (a : ↥(ids T Z)) : (rep T Z a).val ∈ E T a.val :=
  (mem_inter.mp ((mem_filter.mp a.property).2).2.choose_spec).2

lemma connect_rep (i : Ix m) (x : (↑Z : Set (Fin n))) (hx : x.val ∈ T.C i) :
    ∃ a : ↥(ids T Z), (VG T.G Z).Reachable (rep T Z a) x := by
  induction i using WellFoundedLT.induction generalizing x with
  | ind i ih =>
    by_cases h : Z ∩ R T i = ∅
    · have he : x.val ∈ E T i := by
        refine mem_sdiff.mpr ⟨hx,fun hn => ?_⟩
        have g : x.val ∈ Z ∩ R T i := mem_inter.mpr ⟨x.property,hn⟩
        rw [h] at g; exact notMem_empty _ g
      let a : ↥(ids T Z) := ⟨i,mem_filter.mpr ⟨mem_univ _,h,_,mem_inter.mpr ⟨x.property,he⟩⟩⟩
      exact ⟨a,reach_same T (i := i) (exC T (rep_mem T Z a)) hx⟩
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr h
    let b : (↑Z : Set (Fin n)) := ⟨y,(mem_inter.mp hy).1⟩
    have hyR : b.val ∈ R T i := (mem_inter.mp hy).2
    have hn : i ≠ 0 := by intro e; rw [e] at h; simp [R] at h
    obtain ⟨a,ha⟩ := ih _ (T.plt i hn) b (rexp T _ hyR)
    exact ⟨a,ha.trans (reach_same T (rex T hyR) hx)⟩

lemma rep_le (Z : Finset (Fin n)) {a b : ↥(ids T Z)}
    (h : (VG T.G Z).Reachable (rep T Z a) (rep T Z b)) : a.val ≤ b.val := by
  have ha : (rep T Z a).val ∈ BV T a.val := by simp [(mE T).mp (rep_mem T Z a)]
  have hb := (mBV T).mp (inB T ((mem_filter.mp a.property).2).1 h ha)
  rw [(mE T).mp (rep_mem T Z b)] at hb
  exact ale T hb

lemma cc_eq (Z : Finset (Fin n)) : cc T.G Z = (ids T Z).card := by
  let f := fun a => (VG T.G Z).connectedComponentMk (rep T Z a)
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have e : (VG T.G Z).Reachable (rep T Z a) (rep T Z b) :=
        SimpleGraph.ConnectedComponent.exact h
      exact Subtype.ext (le_antisymm (rep_le T Z e) (rep_le T Z e.symm))
    · intro c
      obtain ⟨a,ha⟩ := connect_rep T _ (Quot.out c) (hC T _)
      exact ⟨a,(SimpleGraph.ConnectedComponent.sound ha).trans (Quot.out_eq c)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

end ToughTree
end

/-! ## Q4. Edge-critical cuts -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
open OMA.Aux_2603_05100_H1

/-- Domination of component count by a vertex map which hits every component. -/
lemma pull_cc {n : ℕ} {A B : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    (f : Fin n → Fin n) (m : ∀ x ∈ B, f x ∈ A)
    (step : ∀ x ∈ B, ∀ y ∈ B, H.Adj x y → f x = f y ∨ G.Adj (f x) (f y))
    (sur : ∀ x ∈ A, ∃ y ∈ B, f y = x ∨ G.Adj (f y) x) :
    cc G A ≤ cc H B := by
  let F : (↑B : Set (Fin n)) → (↑A : Set (Fin n)) := fun x => ⟨f x.val,m _ x.property⟩
  have hf : ∀ x y, (VG H B).Adj x y → (VG G A).Reachable (F x) (F y) := by
    intro x y e
    rcases step _ x.property _ y.property e with h|h
    · rw [show F x = F y from Subtype.ext h]
    · exact (show (VG G A).Adj (F x) (F y) from h).reachable
  let g : (VG H B).ConnectedComponent → (VG G A).ConnectedComponent :=
    fun c => (VG G A).connectedComponentMk (F (Quot.out c))
  apply Nat.card_le_card_of_surjective g
  intro c
  obtain ⟨y,hy,he⟩ := sur _ (Quot.out c).property
  let b : (↑B : Set (Fin n)) := ⟨y,hy⟩
  let d := (VG H B).connectedComponentMk b
  refine ⟨d,?_⟩
  have h1 : (VG H B).Reachable (Quot.out d) b :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq d)
  have h2 : (VG G A).Reachable (F b) (Quot.out c) := by
    rcases he with h|h
    · rw [show F b = Quot.out c from Subtype.ext h]
    · exact (show (VG G A).Adj (F b) (Quot.out c) from h).reachable
  exact (SimpleGraph.ConnectedComponent.sound ((reach_map _ _ F hf _ _ h1).trans h2)).trans
    (Quot.out_eq c)

abbrev de (u v : Fin n) := T.G.deleteEdges {s(u,v)}

def Bad (u v : Fin n) (A : Finset (Fin n)) : Prop :=
  1 < cc (de T u v) A ∧ (Aᶜ.card : ℚ) < T.t * cc (de T u v) A

lemma bad (h : T.G.Adj x y) : ∃ A, Bad T x y A := by
  have hh := T.mini.2.2 s(x,y) h
  unfold ToughAtLeast at hh
  push Not at hh
  obtain ⟨S,a,b⟩ := hh
  exact ⟨Sᶜ,by simpa only [Bad,de,cc_cpl,compl_compl] using And.intro a b⟩

variable {u v p q : Fin n} {A : Finset (Fin n)}
lemma bad_lt (h : Bad T u v A) {B : Finset (Fin n)} (ha : A.card ≤ B.card) :
    cc T.G B < cc (de T u v) A := by
  by_contra! b
  have lt := tc T B (h.1.trans_le b)
  have h1 : (Bᶜ.card : ℚ) ≤ Aᶜ.card := by
    exact_mod_cast (show Bᶜ.card ≤ Aᶜ.card by rw [card_compl,card_compl];omega)
  have h2 : (cc (de T u v) A : ℚ) ≤ cc T.G B := by exact_mod_cast b
  nlinarith [h.2,T.ht]

lemma flip_bad (h : Bad T u v A) : Bad T v u A := by simpa only [Bad,de,Sym2.eq_swap] using h

lemma edge_del (h : T.G.Adj x y) (d : x ≠ u ∨ y ≠ v)
    (e : x ≠ v ∨ y ≠ u) : (de T u v).Adj x y := by
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨h,fun f => ?_⟩
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp f) with ⟨f,g⟩|⟨f,g⟩
  · exact d.elim (· f) (· g)
  exact e.elim (· f) (· g)

lemma only_bridge (h : Bad T u v A) :
    u ∈ A ∧ v ∈ A ∧ ∀ z ∈ A, T.G.Adj u z → T.G.Adj v z → False := by
  have e : ∃ x y, (VG T.G A).Adj x y ∧ ¬(VG (de T u v) A).Reachable x y := by
    by_contra! hh
    exact (bad_lt T h le_rfl).not_ge
      (card_cc_le (VG (de T u v) A) (VG T.G A) id id (fun _ => rfl) hh)
  obtain ⟨x,y,he,hn⟩ := e
  have hxy : s(x.val,y.val)=s(u,v) := by
    by_contra d
    exact hn (SimpleGraph.Adj.reachable (G := VG (de T u v) A)
      (SimpleGraph.deleteEdges_adj.mpr ⟨he,fun b => d (Set.mem_singleton_iff.mp b)⟩))
  obtain ⟨hu,hv,hb⟩ : ∃ (hu : u ∈ A) (hv : v ∈ A),
      ¬ (VG (de T u v) A).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
    rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨x.property,y.property,hn⟩
    exact ⟨y.property,x.property,fun r => hn r.symm⟩
  refine ⟨hu,hv,?_⟩
  intro z hz a b
  have ha : (VG (de T u v) A).Adj ⟨u,hu⟩ ⟨z,hz⟩ :=
    edge_del T a (.inr b.ne') (.inr a.ne')
  have hh : (VG (de T u v) A).Adj ⟨v,hv⟩ ⟨z,hz⟩ :=
    edge_del T b (.inr b.ne') (.inr a.ne')
  exact hb (ha.reachable.trans hh.reachable.symm)

end ToughTree
end

/-! ## Q5. Endpoint isolation and the exchange obstruction -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
open OMA.Aux_2603_05100_H1
variable {u v p q : Fin n} {A : Finset (Fin n)}

lemma br_supp (h : Bad T u v A) (hu : u ∈ R T i) (hv : v ∈ R T i) (_hne : u ≠ v)
    (hx : x ∈ A) (g : x ∈ T.C i) : x = u ∨ x = v := by
  by_contra! H
  exact (only_bridge T h).2.2 x hx (C_adj T (rex T hu) g H.1.symm)
    (C_adj T (rex T hv) g H.2.symm)

lemma lift_iso (h : Bad T u v A) (hu : u ∈ R T i) (hv : v ∈ R T i)
    (hp : p ∈ E T i) (hl : Leaf T i) (hne : u ≠ v)
    (hx : x ∈ A) (e : T.G.Adj u x) : x = v := by
  by_contra ne
  have hpA : p ∉ A := by
    intro a
    rcases br_supp T h hu hv hne a (exC T hp) with d|d
    · exact (mem_sdiff.mp hp).2 (d.symm ▸ hu)
    exact (mem_sdiff.mp hp).2 (d.symm ▸ hv)
  let B := insert p (A.erase u)
  have hA : A.card ≤ B.card := by
    have hh : p ∉ A.erase u := fun r => hpA (mem_erase.mp r).2
    rw [show B = _ from rfl,card_insert_of_notMem hh,card_erase_add_one (only_bridge T h).1]
  apply (bad_lt T h hA).not_ge
  let f := fun z => if z=p then v else z
  have hb : ∀ z ∈ B, z ≠ p → z ≠ u ∧ z ∈ A := by
    intro z hz hd
    exact mem_erase.mp ((mem_insert.mp hz).resolve_left hd)
  have nh : ∀ z ∈ B, T.G.Adj p z → z = v := by
    intro z hz hz'
    obtain ⟨nz,za⟩ := hb z hz hz'.ne'
    exact (br_supp T h hu hv hne za (leaf_nb T hl hp hz')).resolve_left nz
  apply pull_cc f
  · intro z hz
    dsimp [f];split
    · exact (only_bridge T h).2.1
    next d => exact (hb z hz d).2
  · intro y hy z hz e
    by_cases a : y=p
    · subst y;exact .inl (by simp [f,nh z hz e])
    by_cases b : z=p
    · subst z;exact .inl (by simp [f,nh y hy e.symm])
    right
    simp only [f,if_neg a,if_neg b]
    exact edge_del T e (.inl (hb y hy a).1) (.inr (hb z hz b).1)
  · intro y hy
    have nd : y ≠ p := by rintro rfl;exact hpA hy
    by_cases a : y=u
    · subst y
      have qx : x ≠ p := by rintro rfl;exact hpA hx
      refine ⟨x,mem_insert_of_mem (mem_erase.mpr ⟨e.ne',hx⟩),.inr ?_⟩
      simp only [f,if_neg qx]
      exact edge_del T e.symm (.inl e.ne') (.inl ne)
    exact ⟨y,mem_insert_of_mem (mem_erase.mpr ⟨a,hy⟩),.inl (if_neg nd)⟩

def IsoPair (A : Finset (Fin n)) (u v : Fin n) : Prop :=
  Bad T u v A ∧ u ≠ v ∧ (∀ z ∈ A, T.G.Adj u z → z=v) ∧ (∀ z ∈ A, T.G.Adj v z → z=u)

lemma get_pair (hl : Leaf T i) (hu : u ∈ R T i) (hv : v ∈ R T i) (d : u ≠ v) :
    ∃ A, IsoPair T A u v := by
  obtain ⟨A,h⟩ := bad T (C_adj T (rex T hu) (rex T hv) d)
  obtain ⟨p,hp⟩ := E_ne T i
  exact ⟨A,h,d,fun _ a => lift_iso T h hu hv hp hl d a,
    fun _ a => lift_iso T (flip_bad T h) hv hu hp hl d.symm a⟩

def rest (A : Finset (Fin n)) (u v : Fin n) := (A.erase u).erase v

lemma rest_avoid (h : IsoPair T A u v) (hx : x ∈ rest A u v)
    (hc : u ∈ T.C i ∨ v ∈ T.C i) : x ∉ T.C i := by
  intro b
  obtain ⟨d,e,a⟩ : x ≠ v ∧ x ≠ u ∧ x ∈ A := by simpa only [rest,mem_erase] using hx
  rcases hc with g|g
  · exact d (h.2.2.1 x a (C_adj T g b e.symm))
  exact e (h.2.2.2 x a (C_adj T g b d.symm))

lemma rest_card (h : IsoPair T A u v) : (rest A u v).card + 2 = A.card := by
  obtain ⟨hu,hv,-⟩ := only_bridge T h.1
  have hv' : v ∈ A.erase u := mem_erase.mpr ⟨h.2.1.symm,hv⟩
  exact (congrArg (· + 1) (card_erase_add_one hv')).trans (card_erase_add_one hu)

lemma no_pair_swap (h : IsoPair T A u v) (hp : p ∉ rest A u v) (hq : q ∉ rest A u v)
    (pq : p ≠ q) (ne : ¬T.G.Adj p q)
    (ip : ∀ z ∈ rest A u v, ¬T.G.Adj p z)
    (iq : ∀ z ∈ rest A u v, ¬T.G.Adj q z) : False := by
  let S := rest A u v
  let B := insert p (insert q S)
  have hA : A.card ≤ B.card := by
    have hh : p ∉ insert q S := by simp [S,hp,pq]
    dsimp [B,S] at *
    rw [card_insert_of_notMem hh,card_insert_of_notMem hq]
    exact (rest_card T h).symm.le
  apply (bad_lt T h.1 hA).not_ge
  obtain ⟨a,b,-⟩ := only_bridge T h.1
  let f := fun z => if z=p then u else if z=q then v else z
  have hs (z : Fin n) (hz : z ∈ S) : f z = z := by
    have ap : z ≠ p := by rintro rfl;exact hp hz
    have aq : z ≠ q := by rintro rfl;exact hq hz
    simp [f,ap,aq]
  have cmp (z : Fin n) (hz : z ∈ S) : z ≠ v ∧ z ≠ u ∧ z ∈ A := by
    simpa only [S,rest,mem_erase] using hz
  have sb (x : Fin n) (hx : x ∈ B) (y : Fin n) (hy : y ∈ B) (he : T.G.Adj x y) :
      x ∈ S := by
    simp only [B,mem_insert] at hx hy
    rcases hx with rfl|rfl|hz
    · rcases hy with rfl|rfl|hy
      · exact (he.ne rfl).elim
      · exact (ne he).elim
      exact (ip _ hy he).elim
    · rcases hy with rfl|rfl|hy
      · exact (ne he.symm).elim
      · exact (he.ne rfl).elim
      exact (iq _ hy he).elim
    exact hz
  apply pull_cc f
  · intro z hz
    simp only [B,mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · simpa [f] using a
    · simpa [f,pq.symm] using b
    rw [hs z hz];exact (cmp z hz).2.2
  · intro x hx y hy e
    have hxS := sb _ hx _ hy e
    have hyS := sb _ hy _ hx e.symm
    rw [hs _ hxS,hs _ hyS]
    exact .inr (edge_del T e (.inl (cmp x hxS).2.1) (.inl (cmp x hxS).1))
  · intro x hx
    by_cases hu : x=u
    · exact ⟨p,mem_insert_self _ _,.inl (by simp [f,hu])⟩
    by_cases hv : x=v
    · exact ⟨q,mem_insert_of_mem (mem_insert_self _ _),.inl (by simp [f,pq.symm,hv])⟩
    have r : x ∈ S := mem_erase.mpr ⟨hv,mem_erase.mpr ⟨hu,hx⟩⟩
    exact ⟨x,mem_insert_of_mem (mem_insert_of_mem r),.inl (hs _ r)⟩

end ToughTree
end

/-! ## Q6. Disjoint leaf supports and the strict bound -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
open OMA.Aux_2603_05100_H1
variable {u v p q : Fin n} {A : Finset (Fin n)}

lemma leaf_nz (hl : Leaf T i) : i ≠ 0 := by
  rintro rfl
  exact root_internal T hl

lemma rs_big (hi : i ≠ 0) : 2 < (R T i).card := by
  have h : (2 : ℚ) < (R T i).card := by linarith [T.ht,sep_card T hi]
  exact_mod_cast h

lemma other_sep (hi : i ≠ 0) (u : Fin n) : ∃ v ∈ R T i, u ≠ v := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((R T i).erase u).card by
    have h := rs_big T hi
    by_cases a : u ∈ R T i
    · have := card_erase_add_one a;omega
    rw [erase_eq_of_notMem a];omega)
  exact ⟨v,(mem_erase.mp hv).2,(mem_erase.mp hv).1.symm⟩

lemma leaf_disj (hi : Leaf T i) (hj : Leaf T j) (d : i ≠ j) :
    Disjoint (R T i) (R T j) := by
  apply disjoint_left.mpr
  intro u hu hu'
  obtain ⟨v,hv,nv⟩ := other_sep T (leaf_nz T hi) u
  obtain ⟨A,h⟩ := get_pair T hi hu hv nv
  obtain ⟨p,hp⟩ := E_ne T i
  obtain ⟨q,hq⟩ := E_ne T j
  have np : ∀ z ∈ rest A u v, z ∉ T.C i :=
    fun _ a => rest_avoid T h a (.inl (rex T hu))
  have nq : ∀ z ∈ rest A u v, z ∉ T.C j :=
    fun _ a => rest_avoid T h a (.inl (rex T hu'))
  have qi : q ∉ T.C i := by
    intro a
    have g := hanc T a
    rw [(mE T).mp hq] at g
    exact d (leaf_end T hj g).symm
  exact no_pair_swap T h (fun a => np _ a (exC T hp)) (fun a => nq _ a (exC T hq))
    (fun e => qi (e ▸ exC T hp)) (fun e => qi (leaf_nb T hi hp e))
    (fun _ a b => np _ a (leaf_nb T hi hp b))
    (fun _ a b => nq _ a (leaf_nb T hj hq b))

lemma cut_upper (h : IsoPair T A u v) :
    cc (de T u v) A ≤ cc T.G (rest A u v) + 2 := by
  let H := VG (de T u v) A
  let K := VG T.G (rest A u v)
  let L : Type := ((↑(rest A u v) : Set (Fin n)) : Type)
  let U : Type := ((↑A : Set (Fin n)) : Type)
  have ma : ∀ x ∈ rest A u v, x ≠ v ∧ x ≠ u ∧ x ∈ A :=
    fun _ a => by simpa only [rest,mem_erase] using a
  let f : L → U := fun x => ⟨x.val,(ma _ x.property).2.2⟩
  have adj : ∀ x y, K.Adj x y → H.Reachable (f x) (f y) := by
    intro x y e
    exact (show H.Adj (f x) (f y) from edge_del T e
      (.inl (ma _ x.property).2.1) (.inl (ma _ x.property).1)).reachable
  obtain ⟨a,b,-⟩ := only_bridge T h.1
  let g : Option (Option K.ConnectedComponent) → H.ConnectedComponent
    | none => H.connectedComponentMk ⟨u,a⟩
    | some none => H.connectedComponentMk ⟨v,b⟩
    | some (some c) => H.connectedComponentMk (f (Quot.out c))
  have hg : Function.Surjective g := by
    intro c
    let x := Quot.out c
    by_cases d : x.val = u
    · exact ⟨none,(congrArg H.connectedComponentMk (Subtype.ext d.symm)).trans (Quot.out_eq c)⟩
    by_cases e : x.val = v
    · exact ⟨some none,(congrArg H.connectedComponentMk (Subtype.ext e.symm)).trans (Quot.out_eq c)⟩
    let y : L := ⟨x.val,mem_erase.mpr ⟨e,mem_erase.mpr ⟨d,x.property⟩⟩⟩
    let b := K.connectedComponentMk y
    have hr : K.Reachable (Quot.out b) y := SimpleGraph.ConnectedComponent.exact (Quot.out_eq b)
    exact ⟨some (some b),(SimpleGraph.ConnectedComponent.sound (reach_map H K f adj _ _ hr)).trans
      (Quot.out_eq c)⟩
  have hh := Nat.card_le_card_of_surjective g hg
  rw [Finite.card_option,Finite.card_option] at hh
  exact hh

lemma cut_strict (h : IsoPair T A u v) :
    ((rest A u v)ᶜ.card : ℚ) - T.t * cc T.G (rest A u v) < 2*T.t + 2 := by
  have g : (cc (de T u v) A : ℚ) ≤ cc T.G (rest A u v) + (2 : ℚ) := by
    exact_mod_cast cut_upper T h
  have e : ((rest A u v)ᶜ.card : ℚ) = Aᶜ.card + (2 : ℚ) := by
    exact_mod_cast (show (rest A u v)ᶜ.card = Aᶜ.card + 2 by
      have := rest_card T h
      rw [card_compl,card_compl]
      have := card_le_univ A
      omega)
  nlinarith [h.1.2,T.ht]

end ToughTree
end

/-! ## Q7. Eliminating the low toughness range -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
open OMA.Aux_2603_05100_H1
variable {u v p q : Fin n} {A : Finset (Fin n)}

lemma f_penult : ∃ i, ¬Leaf T i ∧ ∀ j ∈ kids T i, Leaf T j := by
  let D := univ.filter fun j => ¬ Leaf T j
  have hd : D.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,root_internal T⟩⟩
  refine ⟨D.max' hd,(mem_filter.mp (max'_mem D hd)).2,?_⟩
  intro j hj
  by_contra h
  exact (kidlt T hj).not_ge (le_max' D j (mem_filter.mpr ⟨mem_univ _,h⟩))

lemma f_neighborhood (hi : ¬ Leaf T i) (h : ∀ j ∈ kids T i, Leaf T j)
    (hw : x ∈ E T i) :
    ∃ j ∈ kids T i, ∀ z, T.G.Adj x z → z ∈ T.C i ∨ z ∈ T.C j := by
  obtain ⟨j,hj,hg⟩ : ∃ j ∈ kids T i, ∀ l ∈ kids T i, x ∈ R T l → j = l := by
    by_cases he : ∃ j ∈ kids T i, x ∈ R T j
    · obtain ⟨j,hj,b⟩ := he
      refine ⟨j,hj,fun l hl g => ?_⟩
      by_contra d
      exact disjoint_left.mp (leaf_disj T (h j hj) (h l hl) d) b g
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hi
    exact ⟨j,hj,fun l hl g => (he ⟨l,hl,g⟩).elim⟩
  refine ⟨j,hj,?_⟩
  intro z e
  obtain ⟨k,hk,hz⟩ := T.edges _ _ e
  by_cases d : i = k
  · exact .inl (d.symm ▸ hz)
  have a := hanc T hk
  rw [(mE T).mp hw] at a
  obtain ⟨l,hl,al⟩ := akid T a d
  have g : l = k := leaf_end T (h l hl) al
  subst k
  have xR : x ∈ R T l := by rw [Rkid T hl];exact mem_inter.mpr ⟨hk,exC T hw⟩
  rw [hg l hl xR]
  exact .inr hz

lemma big_t : 2 < T.t := by
  by_contra! small
  obtain ⟨i,hi,h⟩ := f_penult T
  obtain ⟨w,hw⟩ := E_ne T i
  obtain ⟨j,hj,hg⟩ := f_neighborhood T hi h hw
  obtain ⟨p,hp⟩ := E_ne T j
  have nz := (mkids T).mp hj |>.1
  have Rsub : R T j ⊆ T.C i := by rw [Rkid T hj];exact inter_subset_right
  have hpc : p ∉ T.C i := by
    intro a
    exact (mem_sdiff.mp hp).2 (by rw [Rkid T hj];exact mem_inter.mpr ⟨exC T hp,a⟩)
  have pw : p ≠ w := by rintro rfl; exact hpc (exC T hw)
  have hb : 1 < ((R T j).erase w).card := by
    have := rs_big T nz
    by_cases e : w ∈ R T j
    · have := card_erase_add_one e;omega
    rw [erase_eq_of_notMem e];omega
  obtain ⟨u,hu,v,hv,d⟩ := one_lt_card.mp hb
  obtain ⟨uw,uR⟩ := mem_erase.mp hu
  obtain ⟨vw,vR⟩ := mem_erase.mp hv
  have ui := Rsub uR
  have vi := Rsub vR
  have adj := C_adj T ui vi d
  let M := ((T.C i).erase u).erase v
  let CN := insert p M
  have pm : p ∉ M := fun b => hpc (mem_erase.mp (mem_erase.mp b).2).2
  have hCN : ∀ y ∈ CN, T.G.Adj u y ∧ T.G.Adj v y := by
    intro y e
    rcases mem_insert.mp e with rfl|hM
    · have a : y ≠ u := by rintro rfl;exact hpc ui
      have b : y ≠ v := by rintro rfl;exact hpc vi
      exact ⟨C_adj T (rex T uR) (exC T hp) a.symm,C_adj T (rex T vR) (exC T hp) b.symm⟩
    obtain ⟨a,b,c⟩ : y ≠ v ∧ y ≠ u ∧ y ∈ T.C i := by simpa only [M,mem_erase] using hM
    exact ⟨C_adj T ui c b.symm,C_adj T vi c a.symm⟩
  have hc : 2*T.t ≤ (CN.card : ℚ) := by
    have hst : R T j ⊂ T.C i := ⟨Rsub,fun e => T.inc i j (kidlt T hj).ne (e.trans (rex T))⟩
    have hv' : v ∈ (T.C i).erase u := mem_erase.mpr ⟨d.symm,vi⟩
    have h1 := card_lt_card hst
    have h2 := card_erase_add_one hv'
    have h3 := card_erase_add_one ui
    have h4 : CN.card = M.card+1 := card_insert_of_notMem pm
    apply (sep_card T nz).trans
    exact_mod_cast (show (R T j).card ≤ CN.card by dsimp [M] at h4;omega)
  have hW : ({p,w} : Finset (Fin n)) ⊆ CN := by
    intro y hy
    rcases mem_insert.mp hy with rfl|b
    · exact mem_insert_self _ _
    rw [mem_singleton.mp b]
    exact mem_insert_of_mem (mem_erase.mpr ⟨vw.symm,mem_erase.mpr ⟨uw.symm,exC T hw⟩⟩)
  apply T.mini.2.2 s(u,v) adj
  refine del_tough n T.G T.t u v CN {p,w} (by linarith [T.ht]) T.mini.1 adj hCN hc ?_ hW ?_
  · simpa [pw] using small
  intro y hy z e
  have hz : z ∈ T.C i ∨ z ∈ T.C j := by
    rcases mem_insert.mp hy with rfl|b
    · exact .inr (leaf_nb T (h j hj) hp e)
    rw [mem_singleton.mp b] at e
    exact hg z e
  by_cases dz : z = u
  · exact .inl dz
  exact .inr (.inr (.inl (hz.elim (fun g => C_adj T ui g (Ne.symm dz))
    (fun g => C_adj T (rex T uR) g (Ne.symm dz)))))

end ToughTree
end

/-! ## D0. Subtree gains and conditional optima -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}

def prize (U Z : Finset (Fin n)) : ℚ := if U = ∅ ∧ Z.Nonempty then T.t else 0
def bill (i : Ix m) (X : Finset (Fin n)) : ℚ :=
  prize T (X ∩ R T i) (X ∩ E T i) - ((E T i \ X).card : ℚ)
def gain (i : Ix m) (X : Finset (Fin n)) : ℚ := ∑ j ∈ sub T i, bill T j X

lemma gain_step (i : Ix m) (X : Finset (Fin n)) :
    gain T i X = bill T i X + ∑ j ∈ kids T i, gain T j X := sub_sum T i (fun v => bill T v X)

lemma total_gain (X : Finset (Fin n)) :
    gain T 0 X = T.t * cc T.G X - (Xᶜ.card : ℚ) := by
  have he (F : Finset (Fin n)) :
      ((F \ X).card : ℚ) = ∑ x ∈ F, if x ∉ X then (1 : ℚ) else 0 := by
    rw [← sum_filter]
    have hh : F.filter (fun x => x ∉ X) = F \ X := by ext; simp
    rw [hh];simp
  unfold gain bill
  rw [sum_sub_distrib,cc_eq]
  congr 1
  · simp only [prize,sub_zero,ids,hits]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    congr 3;ext;simp [hits]
  · simp_rw [he]
    rw [BV_sum]
    have hb : BV T 0 = univ := by ext; simp [azero]
    rw [hb,←he]
    congr 2

lemma upper_gain (h : T.t ≤ (Xᶜ.card : ℚ)) : gain T 0 X ≤ 0 := by
  rw [total_gain,sub_nonpos]
  by_cases b : 1 < cc T.G X
  · exact tc T X b
  have hv : (cc T.G X : ℚ) ≤ 1 := by exact_mod_cast le_of_not_gt b
  nlinarith [T.ht]

lemma cap_bag (i : Ix m) : 2 * T.t + 1 ≤ ((T.C i).card : ℚ) := by
  obtain ⟨j,hj,hh⟩ : ∃ j, j ≠ 0 ∧ R T j ⊂ T.C i := by
    by_cases e : i = 0
    · subst i
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show kids T 0 ≠ ∅ from root_internal T)
      refine ⟨j,((mkids T).mp hj).1,?_,?_⟩
      · rw [Rkid T hj];exact inter_subset_right
      · exact fun h => T.inc 0 j (kidlt T hj).ne (h.trans (rex T))
    exact ⟨i,e,rex T,fun h => T.inc i (T.p i) (T.plt i e).ne' (h.trans (rexp T i))⟩
  have b : ((R T j).card : ℚ)+1 ≤ (T.C i).card := by
    exact_mod_cast (show (R T j).card+1 ≤ (T.C i).card from card_lt_card hh)
  linarith [sep_card T hj]

lemma upper_bag (i : Ix m) (h : (X ∩ T.C i).card ≤ 2) : gain T 0 X ≤ 0 := by
  apply upper_gain
  have he : (T.C i) \ X ⊆ Xᶜ := fun _ a => mem_compl.mpr (mem_sdiff.mp a).2
  have b : (T.C i).card ≤ Xᶜ.card + 2 := by
    have b := card_sdiff_add_card_inter (T.C i) X
    rw [inter_comm] at b
    exact b ▸ add_le_add (card_le_card he) h
  have hc : ((T.C i).card : ℚ) ≤ Xᶜ.card + (2 : ℚ) := by exact_mod_cast b
  linarith [T.ht,cap_bag T i]

lemma match_small (h : X ∩ Z = Y ∩ Z) (g : U ⊆ Z) : X ∩ U = Y ∩ U := by
  ext x
  have f := Finset.ext_iff.mp h x
  simp only [mem_inter] at *
  exact ⟨fun a => ⟨(f.mp ⟨a.1,g a.2⟩).1,a.2⟩,fun b => ⟨(f.mpr ⟨b.1,g b.2⟩).1,b.2⟩⟩

lemma bill_eq (h : X ∩ T.C i = Y ∩ T.C i) : bill T i X = bill T i Y := by
  have he := match_small h (exC T)
  have g : E T i \ X = E T i \ Y := by
    ext x
    have e := Finset.ext_iff.mp he x
    simp only [mem_sdiff,mem_inter] at *
    tauto
  rw [bill,bill,he,g,match_small h (rex T)]

lemma gain_eq (h : ∀ j, Anc T i j → X ∩ T.C j = Y ∩ T.C j) :
    gain T i X = gain T i Y :=
  sum_congr rfl fun j hj => bill_eq T (h j ((msub T).mp hj))

lemma maximizer (i : Ix m) (W : Finset (Fin n)) :
    ∃ X : Finset (Fin n), X ∩ R T i = W ∩ R T i ∧
      ∀ Y : Finset (Fin n), Y ∩ R T i = W ∩ R T i → gain T i Y ≤ gain T i X := by
  let S := univ.filter (fun X : Finset (Fin n) => X ∩ R T i = W ∩ R T i)
  have hs : S.Nonempty := ⟨W,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨X,hx,he⟩ := exists_max_image S (gain T i) hs
  exact ⟨X,(mem_filter.mp hx).2,fun Y hy => he Y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

def best (i : Ix m) (W : Finset (Fin n)) := (maximizer T i W).choose
def g (i : Ix m) (W : Finset (Fin n)) := gain T i (best T i W)
lemma best_eq (i : Ix m) (W : Finset (Fin n)) :
    best T i W ∩ R T i = W ∩ R T i := (maximizer T i W).choose_spec.1
lemma gain_le (h : X ∩ R T i = U ∩ R T i) : gain T i X ≤ g T i U :=
  (maximizer T i U).choose_spec.2 X h
lemma g_eq (h : X ∩ R T i = Y ∩ R T i) : g T i X = g T i Y :=
  le_antisymm (gain_le T ((best_eq T i X).trans h)) (gain_le T ((best_eq T i Y).trans h.symm))

def gam (i : Ix m) : ℚ := if i = 0 then 0 else g T i ∅
def wt (i : Ix m) : ℚ := ((E T i).card : ℚ) + gam T i - ∑ j ∈ kids T i, gam T j

lemma gam_nz (h : i ≠ 0) : gam T i = g T i ∅ := if_neg h
lemma gam_pos (h : i ≠ 0) : T.t ≤ gam T i := by
  rw [gam_nz T h]
  have hh : BV T i ∩ R T i = ∅ := disjoint_iff_inter_eq_empty.mp (BV_disj T i)
  apply le_trans _ (gain_le T (X:=BV T i) (U:=∅) (hh.trans (empty_inter _).symm))
  have hv (j : Ix m) (a : Anc T i j) : E T j ⊆ BV T i := by
    intro x hx;rw [mBV,(mE T).mp hx];exact a
  have hs (j : Ix m) (a : Anc T i j) : E T j \ BV T i = ∅ := sdiff_eq_empty_iff_subset.mpr (hv j a)
  have he : (BV T i ∩ E T i).Nonempty := by
    rw [inter_eq_right.mpr (hv i (aref T i))];exact E_ne T i
  apply le_trans _ (single_le_sum (f := fun j => bill T j (BV T i)) (s := sub T i)
    (a := i) ?_ (by simp))
  · simp [bill,prize,hh,he,hs i (aref T i)]
  intro j hj
  simp only [bill,hs j ((msub T).mp hj),card_empty,Nat.cast_zero,_root_.sub_zero,prize]
  split <;> linarith [T.ht]

end ToughTree
end

/-! ## D1. The local dynamic program -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}

def offer (i : Ix m) (U Z : Finset (Fin n)) : ℚ :=
  prize T U Z + (Z.card : ℚ) - ((E T i).card : ℚ) + ∑ j ∈ kids T i, g T j (U ∪ Z)

lemma decomp (i : Ix m) (X : Finset (Fin n)) :
    X ∩ R T i ∪ X ∩ E T i = X ∩ T.C i := by
  rw [←inter_union_distrib_left,union_comm (R T i),eir]

lemma gtrim (i : Ix m) (X : Finset (Fin n)) : g T i (X ∩ R T i) = g T i X :=
  g_eq T (by ext;simp)

lemma eval_bill (i : Ix m) (X : Finset (Fin n)) :
    bill T i X = prize T (X ∩ R T i) (X ∩ E T i) +
      ((X ∩ E T i).card : ℚ) - ((E T i).card : ℚ) := by
  have h : ((E T i \ X).card : ℚ) + (X ∩ E T i).card = (E T i).card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter (E T i) X
  unfold bill;linarith

lemma offer_upper (i : Ix m) (X : Finset (Fin n)) :
    gain T i X ≤ offer T i (X ∩ R T i) (X ∩ E T i) := by
  rw [gain_step,eval_bill,offer,decomp]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  have h : R T j ⊆ T.C i := by rw [Rkid T hj];exact inter_subset_right
  apply gain_le
  rw [inter_assoc,inter_eq_right.mpr h]

lemma meal (i : Ix m) (W : Finset (Fin n)) (a : W ⊆ T.C i) :
    ∃ X, X ∩ T.C i = W ∧ ∀ j ∈ kids T i, gain T j X = g T j W := by
  let X := W ∪ (kids T i).biUnion (fun j => BV T j ∩ best T j W)
  have he : X ∩ T.C i = W := by
    ext x
    simp only [X,mem_inter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨h|⟨j,hj,b,-⟩,c⟩
      · exact h
      exact (new_kid T hj b c).elim
    exact fun h => ⟨.inl h,a h⟩
  refine ⟨X,he,?_⟩
  intro j hj
  have ht : X ∩ R T j = best T j W ∩ R T j := by
    rw [best_eq]
    apply match_small (Z:=T.C i)
    · rw [he,inter_eq_left.mpr a]
    rw [Rkid T hj];exact inter_subset_right
  apply gain_eq
  intro k hk
  ext x
  by_cases b : x ∈ T.C k
  · simp only [mem_inter,b,and_true]
    rcases vert_bound T hk b with hx|hx
    · simp only [X,mem_inter,mem_union,mem_biUnion]
      constructor
      · rintro (hw|⟨l,hl,hxl,hb⟩)
        · exact (new_kid T hj hx (a hw)).elim
        rw [kid_eq T hj hl ((mBV T).mp hx) ((mBV T).mp hxl)]
        exact hb
      exact fun h => .inr ⟨j,hj,hx,h⟩
    have := Finset.ext_iff.mp ht x
    simpa only [mem_inter,hx,and_true] using this
  simp [b]

lemma take_offer (a : U ⊆ R T i) (b : Z ⊆ E T i) :
    ∃ X, X ∩ R T i = U ∧ X ∩ E T i = Z ∧ gain T i X = offer T i U Z := by
  obtain ⟨X,hx,h⟩ := meal T i (U ∪ Z) (union_subset (a.trans (rex T)) (b.trans (exC T)))
  have hu : X ∩ R T i = U := by
    calc
      _ = X ∩ T.C i ∩ R T i := by rw [inter_assoc,inter_eq_right.mpr (rex T)]
      _ = _ := by
        rw [hx]
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun e => e.1.resolve_right fun z => (mem_sdiff.mp (b z)).2 e.2,
          fun u => ⟨.inl u,a u⟩⟩
  have hz : X ∩ E T i = Z := by
    calc
      _ = X ∩ T.C i ∩ E T i := by rw [inter_assoc,inter_eq_right.mpr (exC T)]
      _ = _ := by
        rw [hx]
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun e => e.1.resolve_left fun u => (mem_sdiff.mp e.2).2 (a u),
          fun z => ⟨.inr z,b z⟩⟩
  exact ⟨X,hu,hz,by rw [gain_step,eval_bill,hu,hz,offer,sum_congr rfl h]⟩

lemma offer_le (a : U ⊆ R T i) (b : Z ⊆ E T i) : offer T i U Z ≤ g T i U := by
  obtain ⟨X,hx,-,he⟩ := take_offer T a b
  rw [←he]
  exact gain_le T (hx.trans (inter_eq_left.mpr a).symm)

lemma small_offer (a : U ⊆ R T i) (b : Z ⊆ E T i) (d : Z.card ≤ 2) :
    offer T i U Z ≤ if i = 0 then 0 else g T i U := by
  split
  next e =>
    subst i
    obtain ⟨X,hx,hz,he⟩ := take_offer T a b
    rw [←he]
    apply upper_bag T 0
    simpa [E,R] using (show (X ∩ E T 0).card ≤ 2 by rw [hz];exact d)
  next _ => exact offer_le T a b

lemma get_offer (a : U ⊆ R T i) :
    ∃ Z ⊆ E T i, offer T i U Z = g T i U := by
  let Z := best T i U ∩ E T i
  have b : Z ⊆ E T i := inter_subset_right
  refine ⟨Z,b,le_antisymm (offer_le T a b) ?_⟩
  have h := offer_upper T i (best T i U)
  rw [best_eq,inter_eq_left.mpr a] at h
  exact h

lemma wt_nn (i : Ix m) : 0 ≤ wt T i := by
  have h := small_offer T (i:=i) (empty_subset _) (empty_subset _) (by simp)
  have e : ∑ j ∈ kids T i, g T j ∅ = ∑ j ∈ kids T i, gam T j :=
    sum_congr rfl fun _ a => (gam_nz T ((mkids T).mp a).1).symm
  simp only [offer,prize,Finset.not_nonempty_empty,and_false,if_false,card_empty,Nat.cast_zero,
    union_self,e] at h
  change 0 ≤ ((E T i).card : ℚ) + (if i = 0 then 0 else g T i ∅) - ∑ j ∈ kids T i, gam T j
  linarith

lemma wt_leaf (h : Leaf T i) : wt T i = ((E T i).card : ℚ) + T.t := by
  have nz := leaf_nz T h
  have hh := gam_pos T nz
  have u : kids T i = ∅ := h
  have g : gam T i ≤ T.t := by
    rw [gam_nz T nz]
    obtain ⟨Z,b,hz⟩ := get_offer T (empty_subset (R T i))
    rw [←hz,offer,u,sum_empty]
    have h1 : (Z.card : ℚ) ≤ (E T i).card := by exact_mod_cast card_le_card b
    unfold prize;split <;> linarith [T.ht]
  rw [wt,u,sum_empty,le_antisymm g hh,_root_.sub_zero]

end ToughTree
end

/-! ## D2. Supermodularity and marginal loss -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}

lemma g_anti (i : Ix m) : Antitone (g T i) := by
  induction i using revInd T with
  | step i ih =>
    intro X Y b
    rw [←gtrim T i X,←gtrim T i Y]
    obtain ⟨Z,hz,e⟩ := get_offer T (inter_subset_right (s₁:=Y) (s₂:=R T i))
    rw [←e]
    refine le_trans ?_ (offer_le T (inter_subset_right (s₁:=X) (s₂:=R T i)) hz)
    have hb : X ∩ R T i ⊆ Y ∩ R T i := inter_subset_inter b (Subset.refl _)
    unfold offer
    apply add_le_add
    · refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
      unfold prize
      have k : Y ∩ R T i = ∅ → X ∩ R T i = ∅ :=
        fun h => eq_empty_of_forall_notMem fun _ a => notMem_empty _ (h ▸ hb a)
      split_ifs with a c
      · exact le_rfl
      · exact (c ⟨k a.1,a.2⟩).elim
      · linarith [T.ht]
      exact le_rfl
    exact sum_le_sum fun j hj => ih j hj (union_subset_union hb (Subset.refl _))

lemma g_super (i : Ix m) (X Y : Finset (Fin n)) :
    g T i X + g T i Y ≤ g T i (X ∪ Y) + g T i (X ∩ Y) := by
  induction i using revInd T generalizing X Y with
  | step i ih =>
    let A := X ∩ R T i
    let B := Y ∩ R T i
    have a : A ⊆ R T i := inter_subset_right
    have b : B ⊆ R T i := inter_subset_right
    have eq : g T i (X ∩ Y) = g T i (A ∩ B) := g_eq T (by ext;simp [A,B])
    rw [eq,←gtrim T i X,←gtrim T i Y,←gtrim T i (X ∪ Y),union_inter_distrib_right]
    change g T i A + g T i B ≤ g T i (A ∪ B) + g T i (A ∩ B)
    by_cases d : A = ∅
    · simp [d,add_comm]
    by_cases f : B = ∅
    · simp [f]
    obtain ⟨Z,hz,ez⟩ := get_offer T a
    obtain ⟨W,hw,ew⟩ := get_offer T b
    rw [←ez,←ew]
    refine le_trans ?_ (add_le_add
      (offer_le T (union_subset a b) (union_subset hz hw))
      (offer_le T (Z:=Z ∩ W) (inter_subset_left.trans a) (inter_subset_left.trans hz)))
    have ea : A ∪ Z ∪ (B ∪ W) = A ∪ B ∪ (Z ∪ W) := by ext;simp;tauto
    have eb : (A ∪ Z) ∩ (B ∪ W) = A ∩ B ∪ Z ∩ W := by
      ext x
      have hx : x ∈ A → x ∉ W := fun xa xw => (mem_sdiff.mp (hw xw)).2 (a xa)
      have hy : x ∈ B → x ∉ Z := fun xb xz => (mem_sdiff.mp (hz xz)).2 (b xb)
      simp only [mem_union,mem_inter]
      tauto
    have k : (∑ j ∈ kids T i, g T j (A ∪ Z)) + (∑ j ∈ kids T i, g T j (B ∪ W)) ≤
        (∑ j ∈ kids T i, g T j (A ∪ B ∪ (Z ∪ W))) + ∑ j ∈ kids T i, g T j (A ∩ B ∪ Z ∩ W) := by
      rw [←sum_add_distrib,←sum_add_distrib,←ea,←eb]
      exact sum_le_sum fun j hj => ih j hj _ _
    have c : ((Z ∪ W).card : ℚ) + (Z ∩ W).card = Z.card + (W.card : ℚ) := by
      exact_mod_cast card_union_add_card_inter Z W
    have p (U Z : Finset (Fin n)) : 0 ≤ prize T U Z := by
      unfold prize;split <;> linarith [T.ht]
    have z : prize T A Z = 0 := if_neg fun h => d h.1
    have w : prize T B W = 0 := if_neg fun h => f h.1
    unfold offer
    linarith [p (A ∪ B) (Z ∪ W),p (A ∩ B) (Z ∩ W)]

def touch (U : Finset (Fin n)) (i : Ix m) : ℚ :=
  if (U ∩ T.C i).Nonempty then wt T i else 0
def cap (i : Ix m) (U : Finset (Fin n)) : ℚ := ∑ j ∈ sub T i, touch T U j

lemma cap_step (i : Ix m) (U : Finset (Fin n)) :
    cap T i U = touch T U i + ∑ j ∈ kids T i, cap T j U := sub_sum T i (touch T U)
lemma touch_nn (U : Finset (Fin n)) (i : Ix m) : 0 ≤ touch T U i := by
  unfold touch;split
  · exact wt_nn T i
  exact le_rfl
lemma cap_nn (i : Ix m) (U : Finset (Fin n)) : 0 ≤ cap T i U :=
  sum_nonneg fun j _ => touch_nn T U j

lemma g_loss (i : Ix m) (U : Finset (Fin n)) :
    g T i ∅ - g T i U ≤ cap T i U := by
  induction i using revInd T with
  | step i ih =>
    by_cases e : U ∩ R T i = ∅
    · rw [←gtrim T i U,e,sub_self]
      exact cap_nn T i U
    have ni : i ≠ 0 := by rintro rfl;simp [R] at e
    have ht : (U ∩ T.C i).Nonempty :=
      (nonempty_iff_ne_empty.mpr e).mono (inter_subset_inter (Subset.refl U) (rex T))
    have p := offer_le T (inter_subset_right (s₁:=U) (s₂:=R T i)) (empty_subset _)
    simp only [offer,prize,Finset.not_nonempty_empty,and_false,if_false,card_empty,Nat.cast_zero,
      union_empty,gtrim] at p
    have m : ∑ j ∈ kids T i, g T j (U ∩ R T i) ≥ ∑ j ∈ kids T i, g T j U :=
      sum_le_sum fun j _ => g_anti T j inter_subset_left
    have l : ∑ j ∈ kids T i, (gam T j - g T j U) ≤ ∑ j ∈ kids T i, cap T j U := by
      apply sum_le_sum
      intro j hj
      rw [gam_nz T ((mkids T).mp hj).1]
      exact ih j hj
    rw [sum_sub_distrib] at l
    rw [cap_step,touch,if_pos ht,wt,gam_nz T ni]
    linarith

lemma add_loss (i : Ix m) (X U : Finset (Fin n)) :
    g T i X - g T i (X ∪ U) ≤ cap T i U := by
  have h : g T i (X ∩ U) ≤ g T i ∅ := g_anti T i (empty_subset _)
  linarith [g_super T i X U,g_loss T i U]

end ToughTree
end

/-! ## D3. What a critical pair pays for -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}

lemma substitute (hi : i ≠ 0) (hx : X ∩ R T i = ∅) :
    gam T i - gain T i X ≤ -gain T 0 X := by
  let B := best T i ∅
  let Y := (X \ BV T i) ∪ (B ∩ BV T i)
  have hB : B ∩ R T i = ∅ := (best_eq T i ∅).trans (empty_inter _)
  have hv (x : Fin n) (hr : x ∈ R T i) : x ∉ X ∧ x ∉ B := by
    exact ⟨fun h => notMem_empty x (hx ▸ mem_inter.mpr ⟨h,hr⟩),
      fun h => notMem_empty x (hB ▸ mem_inter.mpr ⟨h,hr⟩)⟩
  have yin : gain T i Y = gam T i := by
    rw [gam_nz T hi]
    change gain T i Y = gain T i B
    apply gain_eq
    intro j hj
    ext x
    by_cases b : x ∈ T.C j
    · rcases vert_bound T hj b with h|h
      · simp [Y,b,h]
      simp [Y,b,(hv _ h).1,(hv _ h).2]
    simp [b]
  have yo : ∑ j ∈ (sub T i)ᶜ, bill T j Y = ∑ j ∈ (sub T i)ᶜ, bill T j X := by
    apply sum_congr rfl
    intro j hj
    apply bill_eq
    ext x
    by_cases b : x ∈ T.C j
    · have h : x ∉ BV T i := fun g => (mem_compl.mp hj)
        ((msub T).mpr (atr T ((mBV T).mp g) (hanc T b)))
      simp [Y,h]
    simp [b]
  have yhi : R T i ⊆ Yᶜ := by
    intro x hr
    simp [Y,(hv _ hr).1,(hv _ hr).2]
  have yu : gain T 0 Y ≤ 0 := by
    apply upper_gain
    have h : ((R T i).card : ℚ) ≤ Yᶜ.card := by exact_mod_cast card_le_card yhi
    linarith [T.ht,sep_card T hi]
  have de (U : Finset (Fin n)) :
      gain T 0 U = gain T i U + ∑ j ∈ (sub T i)ᶜ, bill T j U := by
    unfold gain;rw [sub_zero]; exact (sum_add_sum_compl (sub T i) _).symm
  rw [de,yin,yo] at yu
  rw [de X]
  linarith

lemma spread (i : Ix m) (X U : Finset (Fin n)) (hi : i ≠ 0)
    (d : ∀ j, (U ∩ T.C j).Nonempty → X ∩ T.C j = ∅) :
    cap T i U ≤ g T i X - gain T i X := by
  induction i using revInd T with
  | step i ih =>
    have h : ∑ j ∈ kids T i, cap T j U ≤
        (∑ j ∈ kids T i, g T j X) - (∑ j ∈ kids T i, gain T j X) := by
      rw [←sum_sub_distrib];exact sum_le_sum fun j hj => ih j hj ((mkids T).mp hj).1
    have b : touch T U i + bill T i X + (∑ j ∈ kids T i, g T j X) ≤ g T i X := by
      rw [touch];split
      next a =>
        have e := d i a
        have r : X ∩ R T i = ∅ := (match_small (Y:=∅) (e.trans (empty_inter _).symm)
          (rex T)).trans (empty_inter _)
        have v : X ∩ E T i = ∅ := (match_small (Y:=∅) (e.trans (empty_inter _).symm)
          (exC T)).trans (empty_inter _)
        have eg : (∑ j ∈ kids T i, g T j X) = ∑ j ∈ kids T i, gam T j := by
          apply sum_congr rfl
          intro j hj
          rw [gam_nz T ((mkids T).mp hj).1]
          exact g_eq T (match_small (Y:=∅) (e.trans (empty_inter _).symm)
            (by rw [Rkid T hj]; exact inter_subset_right))
        rw [eval_bill,r,v,eg,wt,gam_nz T hi,g_eq T (i:=i) (r.trans (empty_inter _).symm)]
        simp [prize];linarith
      next _ =>
        have b := offer_le T (inter_subset_right (s₁:=X) (s₂:=R T i))
          (inter_subset_right (s₁:=X) (s₂:=E T i))
        rw [zero_add,eval_bill,←gtrim T i X]
        unfold offer at b
        rw [decomp] at b
        refine le_trans (add_le_add le_rfl (le_of_eq ?_)) b
        apply sum_congr rfl
        intro j hj
        apply g_eq
        have c : R T j ⊆ T.C i := by rw [Rkid T hj];exact inter_subset_right
        rw [inter_assoc,inter_eq_right.mpr c]
    rw [cap_step,gain_step]
    linarith

lemma entire_bound (hx : X ∩ R T i = ∅) (ht : (U ∩ T.C i).Nonempty)
    (d : ∀ j, (U ∩ T.C j).Nonempty → X ∩ T.C j = ∅) :
    cap T i U ≤ -gain T 0 X := by
  by_cases hi : i ≠ 0
  · have h := spread T i X U hi d
    rw [g_eq T (hx.trans (empty_inter _).symm),←gam_nz T hi] at h
    exact h.trans (substitute T hi hx)
  push Not at hi
  subst i
  have h : ∑ j ∈ kids T 0, cap T j U ≤
        (∑ j ∈ kids T 0, gam T j) - (∑ j ∈ kids T 0, gain T j X) := by
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    have nz := ((mkids T).mp hj).1
    rw [gam_nz T nz,←g_eq T (X:=X) (Y:=∅) (i:=j) (match_small
      ((d 0 ht).trans (empty_inter _).symm) (by rw [Rkid T hj];exact inter_subset_right))]
    exact spread T j X U nz d
  have e : X ∩ E T 0 = ∅ := by simpa [E,R] using d 0 ht
  rw [cap_step,touch,if_pos ht,wt,gain_step,eval_bill,e]
  have ez : gam T 0 = 0 := if_pos rfl
  have p : prize T (X ∩ R T 0) ∅ = 0 := if_neg fun a => Finset.not_nonempty_empty a.2
  rw [p,ez,card_empty,Nat.cast_zero]
  linarith

lemma anchor_bound (hl : Leaf T i) (hu : x ∈ R T i) (hv : y ∈ R T i)
    (e : x ≠ y) :
    cap T (home T x) {x,y} < 2*T.t+2 := by
  obtain ⟨A,h⟩ := get_pair T hl hu hv e
  let X := rest A x y
  have d (j : Ix m) (g : (({x,y} : Finset (Fin n)) ∩ T.C j).Nonempty) :
      X ∩ T.C j = ∅ := by
    obtain ⟨z,hz0⟩ := g
    obtain ⟨a,hz⟩ := mem_inter.mp hz0
    have q : x ∈ T.C j ∨ y ∈ T.C j := by
      simp only [mem_insert,mem_singleton] at a
      rcases a with rfl|rfl
      · exact .inl hz
      exact .inr hz
    apply eq_empty_of_forall_notMem
    intro w hw
    exact rest_avoid T h (mem_inter.mp hw).1 q (mem_inter.mp hw).2
  have t0 : (({x,y} : Finset (Fin n)) ∩ T.C (home T x)).Nonempty :=
    ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,hC T _⟩⟩
  have r0 : X ∩ R T (home T x) = ∅ := by
    exact (match_small (Y:=∅) ((d _ t0).trans (empty_inter _).symm) (rex T)).trans (empty_inter _)
  apply lt_of_le_of_lt (entire_bound T r0 t0 d)
  rw [total_gain,neg_sub]; exact cut_strict T h

end ToughTree
end

/-! ## P0. Leaf paths, private weight and shared charges -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}
variable {l a b : Ix m}

/-- Downward leaves sending a separator vertex as far up as i. -/
def track (i : Ix m) : Finset (Ix m) :=
  univ.filter fun l => Leaf T l ∧ Anc T i l ∧ (R T l ∩ T.C i).Nonempty

lemma track_iff : l ∈ track T i ↔ Leaf T l ∧ Anc T i l ∧ (R T l ∩ T.C i).Nonempty := by
  simp only [track,mem_filter,mem_univ,true_and]

lemma track_le (h : l ∈ track T i) : i ≤ l := ale T ((track_iff T).mp h).2.1
lemma track_anc (h : l ∈ track T i) : Anc T i l := ((track_iff T).mp h).2.1
lemma track_leaf (h : l ∈ track T i) : Leaf T l := ((track_iff T).mp h).1

lemma track_down (h : l ∈ track T i) (g : Anc T j l) (d : i ≤ j) : l ∈ track T j := by
  obtain ⟨hl,-,x,hx⟩ := (track_iff T).mp h
  obtain ⟨r,c⟩ := mem_inter.mp hx
  exact (track_iff T).mpr ⟨hl,g,x,mem_inter.mpr ⟨r,btw T (rex T r) g ((hle T c).trans d)⟩⟩

lemma track_self (hl : Leaf T l) : track T l = {l} := by
  ext j
  rw [mem_singleton]
  constructor
  · exact fun h => (leaf_end T hl (track_anc T h)).symm
  rintro rfl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R T j).card from
    lt_trans (by decide) (rs_big T (leaf_nz T hl)))
  exact (track_iff T).mpr ⟨hl,aref T _,x,mem_inter.mpr ⟨hx,rex T hx⟩⟩

lemma anchor (hl : Leaf T l) : ∃ x ∈ R T l, ∀ y ∈ R T l, home T x ≤ home T y :=
  exists_min_image (R T l) (home T)
    (card_pos.mp (lt_trans (by decide) (rs_big T (leaf_nz T hl))))

def First (l : Ix m) (x : Fin n) : Prop := x ∈ R T l ∧ ∀ y ∈ R T l, home T x ≤ home T y

lemma first_low (h : First T l x) (b : l ∈ track T i) : home T x ≤ i := by
  obtain ⟨z,hz⟩ := ((track_iff T).mp b).2.2
  exact (h.2 z (mem_inter.mp hz).1).trans (hle T (mem_inter.mp hz).2)

lemma first_anc (h : First T l x) (b : l ∈ track T i) : Anc T (home T x) i :=
  acmp T (hanc T (rex T h.1)) (track_anc T b) (first_low T h b)

lemma first_mem (h : First T l x) (b : l ∈ track T i) : x ∈ T.C i :=
  btw T (rex T h.1) (track_anc T b) (first_low T h b)

lemma first_top (hl : Leaf T l) (h : First T l x) : l ∈ track T (home T x) :=
  (track_iff T).mpr ⟨hl,hanc T (rex T h.1),x,mem_inter.mpr ⟨h.1,hC T _⟩⟩

def solo (l i : Ix m) : ℚ := if track T i = {l} then wt T i else 0
def mark (l i : Ix m) : ℚ := if l ∈ track T i then wt T i else 0
def mass (i l : Ix m) : ℚ := ∑ j ∈ sub T i, solo T l j
def load (l : Ix m) : ℚ := ∑ i, mark T l i
def score (l : Ix m) : ℚ := (load T l + mass T 0 l)/2 - wt T l
def spare (i l : Ix m) (U : Finset (Fin n)) := cap T i U - mass T i l

lemma solo_mem (e : track T i = {l}) : l ∈ track T i := e.symm ▸ mem_singleton_self _
lemma mass_none (b : ¬Anc T i l) : mass T i l = 0 := by
  apply sum_eq_zero
  intro j hj
  exact if_neg fun h => b (atr T ((msub T).mp hj) (track_anc T (solo_mem T h)))

lemma mass_step (i l : Ix m) : mass T i l = solo T l i + ∑ j ∈ kids T i, mass T j l :=
  sub_sum T i (solo T l)
lemma spare_step (i l : Ix m) (U : Finset (Fin n)) :
    spare T i l U = touch T U i - solo T l i + ∑ j ∈ kids T i, spare T j l U := by
  simp only [spare,cap_step T i,mass_step T i,sum_sub_distrib]
  ring

lemma off_spare (h : ¬ Anc T i l) : spare T i l U = cap T i U := by
  rw [spare,mass_none T h,_root_.sub_zero]

lemma paid (f : First T l x) (hx : x ∈ U) (i : Ix m) : solo T l i ≤ touch T U i := by
  rw [solo];split
  next e => exact le_of_eq (if_pos (show (U ∩ T.C i).Nonempty from
    ⟨x,mem_inter.mpr ⟨hx,first_mem T f (solo_mem T e)⟩⟩)).symm
  exact touch_nn T U i

lemma use_first (f : First T l x) (hx : x ∈ U) :
    load T l ≤ cap T (home T x) U ∧ mass T 0 l = mass T (home T x) l := by
  have h (i : Ix m) (a : l ∈ track T i) : i ∈ sub T (home T x) := (msub T).mpr (first_anc T f a)
  constructor
  · unfold load
    rw [← sum_subset (subset_univ (sub T (home T x))) (f:=mark T l)
      (fun i _ ni => if_neg fun h' => ni (h i h'))]
    apply sum_le_sum
    intro i _
    rw [mark];split
    next a =>
      have g : (U ∩ T.C i).Nonempty := ⟨x,mem_inter.mpr ⟨hx,first_mem T f a⟩⟩
      rw [touch,if_pos g]
    exact touch_nn T U _
  unfold mass;rw [sub_zero]
  exact (sum_subset (subset_univ _) (fun i _ ni =>
    if_neg fun e => ni (h i (solo_mem T e)))).symm

lemma leaf_weight (hl : Leaf T l) : T.t + 1 ≤ wt T l := by
  rw [wt_leaf T hl]
  have h : (1 : ℚ) ≤ (E T l).card := by
    exact_mod_cast (show 1 ≤ (E T l).card from card_pos.mpr (E_ne T _))
  linarith

end ToughTree
end

/-! ## P1. A surviving path prevents further component losses -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}
variable {l a b : Ix m}

lemma score_base (hl : Leaf T l) : score T l < T.t + 1 := by
  obtain ⟨x,hx,b⟩ := anchor T hl
  obtain ⟨y,hy,e⟩ := other_sep T (leaf_nz T hl) x
  let U : Finset (Fin n) := {x,y}
  have m : x ∈ U := by simp [U]
  have f : First T l x := ⟨hx,b⟩
  obtain ⟨h,hh⟩ := use_first T f m
  have u : cap T (home T x) U < 2*T.t+2 := anchor_bound T hl hx hy e
  have g : mass T (home T x) l ≤ cap T (home T x) U := sum_le_sum fun j _ => paid T f m j
  unfold score
  linarith [leaf_weight T hl]

lemma score_pay (hl : Leaf T l) (f : First T l x) (hy : y ∈ R T l) (e : x ≠ y)
    (p : 2 ≤ spare T (home T x) l {x,y}) : score T l < T.t := by
  obtain ⟨h,hh⟩ := use_first T f (U:={x,y}) (by simp)
  have u := anchor_bound T hl f.1 hy e
  unfold score
  unfold spare at p
  linarith [leaf_weight T hl]

lemma offer_loss (_a : X ⊆ R T i) (d : Z ⊆ E T i) (U : Finset (Fin n)) :
    offer T i X Z - g T i (X ∪ U) ≤ prize T X Z +
      ∑ j ∈ kids T i, (g T j (X∪Z) - g T j (X∪Z∪U)) := by
  let Y := (X ∪ U) ∩ R T i
  have h := offer_le T (U:=Y) inter_subset_right d
  rw [show g T i Y = g T i (X ∪ U) from gtrim T i _] at h
  have b : Y ∪ Z ⊆ X∪Z∪U := by
    intro x e
    simp only [Y,mem_union,mem_inter] at *
    tauto
  have s : (∑ j ∈ kids T i, g T j (X∪Z∪U)) ≤ ∑ j ∈ kids T i, g T j (Y ∪ Z) :=
    sum_le_sum fun j _ => g_anti T j b
  have n : 0 ≤ prize T Y Z := by unfold prize;split <;> linarith [T.ht]
  rw [sum_sub_distrib]
  unfold offer at h ⊢
  linarith

/-- The maintained survivor w runs all the way down to l, so the component
bonus along that path never changes when imposing additional anchors. -/
lemma maintained (f : First T l x) (m : x ∈ U) (hw : y ∈ R T l)
    (wx : y ∈ X) (h : home T y < i) :
    g T i X - g T i (X ∪ U) ≤ spare T i l U := by
  induction i using revInd T generalizing X with
  | step i ih =>
    by_cases a : Anc T i l
    · let W := X ∩ R T i
      have hr := R_ancestor T (rex T hw) a h
      have wy : y ∈ W := mem_inter.mpr ⟨wx,hr⟩
      have sb : W ⊆ R T i := inter_subset_right
      obtain ⟨Z,hz,e⟩ := get_offer T sb
      have p : prize T W Z = 0 :=
        if_neg fun (b : W = ∅ ∧ Z.Nonempty) => notMem_empty y (b.1 ▸ wy)
      have l1 := offer_loss T sb hz U
      rw [p,zero_add,e,gtrim T i X] at l1
      have eg : g T i (W ∪ U) = g T i (X ∪ U) := g_eq T (by ext;simp [W];tauto)
      rw [eg] at l1
      rw [spare_step]
      refine l1.trans (le_add_of_nonneg_of_le (sub_nonneg.mpr (paid T f m i)) ?_)
      apply sum_le_sum
      intro j hj
      exact ih j hj (mem_union_left _ wy) (h.trans (kidlt T hj))
    rw [off_spare T a]
    exact add_loss T i X U

/-- At a positive-weight node the empty choice is not optimal. -/
lemma keeper (ni : i ≠ 0) (h : 0 < wt T i) :
    ∃ Z ⊆ E T i, Z.Nonempty ∧ offer T i ∅ Z = g T i ∅ := by
  obtain ⟨Z,hz,e⟩ := get_offer T (empty_subset (R T i))
  refine ⟨Z,hz,nonempty_iff_ne_empty.mpr ?_,e⟩
  rintro rfl
  have hg : ∑ j ∈ kids T i, g T j ∅ = ∑ j ∈ kids T i, gam T j :=
    sum_congr rfl fun _ hj => (gam_nz T ((mkids T).mp hj).1).symm
  simp only [offer,prize,Finset.not_nonempty_empty,and_false,if_false,card_empty,Nat.cast_zero,
    union_self,hg] at e
  rw [wt,gam_nz T ni] at h
  linarith

lemma charge_start (hl : Leaf T l) (f : First T l x) (a : x ∈ U) (ni : i ≠ 0)
    (c : i = l ∨ 0 < wt T i ∧ E T i ⊆ R T l) :
    gam T i - g T i U ≤ T.t + spare T i l U := by
  rcases c with rfl|⟨hw,hs⟩
  · have gm : gam T i = T.t := by
      have h := wt_leaf T hl
      rw [wt,show kids T i = ∅ from hl,sum_empty] at h
      linarith
    have gz : 0 ≤ g T i U := by
      rw [←gtrim T i U]
      apply le_trans _ (offer_le T inter_subset_right (Subset.refl _))
      rw [offer,show kids T i = ∅ from hl,sum_empty]
      unfold prize;split <;> linarith [T.ht]
    have pp := paid T f a i
    rw [gm,spare_step,show kids T i = ∅ from hl,sum_empty]
    linarith
  obtain ⟨Z,hz,⟨w,hz'⟩,ez⟩ := keeper T ni hw
  have e := offer_loss T (empty_subset (R T i)) hz U
  rw [ez,empty_union,←gam_nz T ni] at e
  have b : prize T ∅ Z = T.t := if_pos ⟨rfl,w,hz'⟩
  rw [b] at e
  rw [spare_step,← add_assoc,add_comm T.t,add_assoc]
  apply e.trans
  apply le_add_of_nonneg_of_le (sub_nonneg.mpr (paid T f a i))
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  have h : home T w = i := (mE T).mp (hz hz')
  exact maintained T f a (hs (hz hz')) (mem_union_right _ hz') (by rw [h];exact kidlt T hj)

end ToughTree
end

/-! ## P2. Restoring the two anchors -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}
variable {l a b : Ix m}

def debt (i : Ix m) (U : Finset (Fin n)) : ℚ := ∑ j ∈ sub T i, ((U ∩ E T j).card : ℚ)

def lag (i l : Ix m) (U : Finset (Fin n)) : ℚ :=
  gam T i - (if i = 0 then 0 else g T i U) + debt T i U - spare T i l U

lemma debt_step (i : Ix m) (U : Finset (Fin n)) :
    debt T i U = ((U ∩ E T i).card : ℚ) + ∑ j ∈ kids T i, debt T j U :=
  sub_sum T i (fun j => ((U ∩ E T j).card : ℚ))

lemma debt_count (i : Ix m) (U : Finset (Fin n)) :
    debt T i U = ((U ∩ BV T i).card : ℚ) := by
  have e (F : Finset (Fin n)) : ((U ∩ F).card : ℚ) =
      ∑ x ∈ F, if x ∈ U then (1 : ℚ) else 0 := by
    rw [←sum_filter]
    have h : F.filter (fun x => x ∈ U) = U ∩ F := by ext;simp [and_comm]
    rw [h];simp
  unfold debt
  simp_rw [e]
  exact BV_sum T _ _

lemma zero_debt (hi : ∀ x ∈ U, ¬ Anc T i (home T x)) : debt T i U = 0 := by
  have h : U ∩ BV T i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact hi x a ((mBV T).mp b)
  rw [debt_count,h,card_empty,Nat.cast_zero]

lemma lag_off (hi : ¬ Anc T i l) (q : ∀ x ∈ U, Anc T (home T x) l) :
    lag T i l U ≤ 0 := by
  have ni : i ≠ 0 := fun h => hi (h.symm ▸ azero T l)
  rw [lag,gam_nz T ni,if_neg ni,zero_debt T (fun x hx a => hi (atr T a (q x hx))),
    off_spare T hi,add_zero,sub_nonpos]
  exact g_loss T i _

lemma lag_step (hc : (U ∩ T.C i).Nonempty) (hs : solo T l i = 0)
    (hu : U.card ≤ 2) :
    lag T i l U + prize T (U ∩ R T i) (U ∩ E T i) ≤
      ∑ j ∈ kids T i, lag T j l U := by
  have h := small_offer T (inter_subset_right (s₁:=U) (s₂:=R T i))
    (inter_subset_right (s₁:=U) (s₂:=E T i)) ((card_le_card inter_subset_left).trans hu)
  rw [offer,decomp,gtrim] at h
  have hh : (∑ j ∈ kids T i, g T j (U ∩ T.C i)) = ∑ j ∈ kids T i, g T j U := by
    apply sum_congr rfl
    intro j hj
    apply g_eq
    have e : R T j ⊆ T.C i := by rw [Rkid T hj];exact inter_subset_right
    rw [inter_assoc,inter_eq_right.mpr e]
  rw [hh] at h
  have hg : (∑ j ∈ kids T i, lag T j l U) = ∑ j ∈ kids T i,
      (gam T j - g T j U + debt T j U - spare T j l U) := by
    apply sum_congr rfl
    intro j hj
    rw [lag,if_neg ((mkids T).mp hj).1]
  rw [hg,lag,debt_step,spare_step,touch,if_pos hc,hs,wt]
  simp only [sum_sub_distrib,sum_add_distrib]
  linarith

lemma lag_kids (ac : Anc T i l) (d : i ≠ l) (q : ∀ x ∈ U, Anc T (home T x) l)
    (b : ∀ j ∈ kids T i, Anc T j l → lag T j l U ≤ T.t) :
    ∑ j ∈ kids T i, lag T j l U ≤ T.t := by
  obtain ⟨j,hj,g⟩ := akid T ac d
  apply le_trans _ (b j hj g)
  rw [← add_sum_erase _ _ hj]
  suffices h : ∑ k ∈ (kids T i).erase j, lag T k l U ≤ 0 from by linarith
  apply sum_nonpos
  intro k hk
  obtain ⟨e,hk⟩ := mem_erase.mp hk
  exact lag_off T (fun a => e (kid_eq T hk hj a g)) q

lemma lag_chain (hl : Leaf T l) (f : First T l x) (hx : x ∈ U) (hu : U.card ≤ 2)
    (ac : Anc T a l) (z : a = l ∨ 0 < wt T a ∧ E T a ⊆ R T l)
    (hU : ∀ u ∈ U, home T u < a ∧ Anc T (home T u) l)
    (zero : ∀ j, Anc T j l → j < a → solo T l j = 0)
    (h : home T x ≤ i) (b : Anc T i l) (e : i ≤ a) :
    lag T i l U + (if i = a then 0 else prize T (U ∩ R T i) (U ∩ E T i)) ≤ T.t := by
  induction i using revInd T with
  | step i ih =>
    by_cases eq : i = a
    · subst i
      have ha : a ≠ 0 := by
        intro d
        have g := (hU x hx).1
        rw [d] at g
        exact (Fin.zero_le _).not_gt g
      have cd := charge_start T hl f hx ha z
      have hd : debt T a U = 0 := zero_debt T fun u hu g =>
        (hU u hu).1.not_ge (ale T g)
      rw [if_pos rfl,lag,if_neg ha,hd]; linarith
    have lo := lt_of_le_of_ne e eq
    have di : i ≠ l := (lo.trans_le (ale T ac)).ne
    have hc : (U ∩ T.C i).Nonempty :=
      ⟨x,mem_inter.mpr ⟨hx,btw T (rex T f.1) b h⟩⟩
    rw [if_neg eq]
    apply (lag_step T hc (zero i b lo) hu).trans
    apply lag_kids T b di (fun u e => (hU u e).2)
    intro j hj aj
    have d : j ≤ a := by
      by_contra! high
      have q := kstep T hj (acmp T b ac e) (acmp T ac aj high.le)
      exact q.elim (fun p => lo.ne p.symm) (fun p => high.ne p)
    have s := ih j hj (h.trans (kidlt T hj).le) aj d
    split_ifs at s
    · linarith
    unfold prize at s;split at s <;> linarith [T.ht]

lemma charge_pair (hl : Leaf T l) (f : First T l x) (hy : y ∈ R T l) (d : x ≠ y)
    (ac : Anc T a l) (z : a = l ∨ 0 < wt T a ∧ E T a ⊆ R T l)
    (h : home T y < a) (zero : ∀ j, Anc T j l → j < a → solo T l j = 0) :
    score T l < T.t := by
  let U : Finset (Fin n) := {x,y}
  have hc : U.card = 2 := by simp [U,d]
  have hx : x ∈ U := by simp [U]
  have ex := (f.2 y hy).trans_lt h
  have step (w : Fin n) (hw : w ∈ U) : home T w < a ∧ Anc T (home T w) l := by
    simp only [U,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨ex,hanc T (rex T f.1)⟩
    exact ⟨h,hanc T (rex T hy)⟩
  have up (w : Fin n) (hw : w ∈ U) : Anc T (home T x) (home T w) := by
    apply acmp T (hanc T (rex T f.1)) (step w hw).2
    simp only [U,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact le_rfl
    exact f.2 _ hy
  have hr : U ∩ R T (home T x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    exact (hlt T (mem_inter.mp hw).2).not_ge (ale T (up w (mem_inter.mp hw).1))
  have p : prize T (U ∩ R T (home T x)) (U ∩ E T (home T x)) = T.t :=
    if_pos ⟨hr,x,mem_inter.mpr ⟨hx,hE T x⟩⟩
  have s := lag_chain T hl f hx hc.le ac z step zero le_rfl (hanc T (rex T f.1)) ex.le
  have db : debt T (home T x) U = 2 := by
    have e : U ⊆ BV T (home T x) := fun _ m => (mBV T).mpr (up _ m)
    rw [debt_count,inter_eq_left.mpr e,hc];norm_num
  have hh : g T (home T x) U = g T (home T x) ∅ := g_eq T (hr.trans (empty_inter _).symm)
  rw [if_neg ex.ne,p,lag,hh,db] at s
  apply score_pay T hl f hy d
  unfold gam at s
  change 2 ≤ spare T (home T x) l U
  linarith

end ToughTree
end

/-! ## B0. A minimal subtree and its escaping support -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}
variable {l a b : Ix m}

def leaves (i : Ix m) := (sub T i).filter (Leaf T)
def roots (i : Ix m) := (leaves T i).biUnion (R T)
def buds (i : Ix m) := (leaves T i).biUnion (E T)
def esc (i : Ix m) := roots T i \ BV T i
def extra (i : Ix m) := BV T i \ (roots T i ∪ buds T i)
def small (i : Ix m) := (esc T i).card ≤ 1
def Lowest (i : Ix m) : Prop :=
  small T i ∧ ∀ j, Anc T i j → i ≠ j → 1 < (esc T j).card

lemma in_leaf : l ∈ leaves T i ↔ Anc T i l ∧ Leaf T l := by
  simp [leaves]

lemma has_leaf (i : Ix m) : (leaves T i).Nonempty := by
  induction i using revInd T with
  | step i ih =>
    by_cases h : Leaf T i
    · exact ⟨i,(in_leaf T).mpr ⟨aref T _,h⟩⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show kids T i ≠ ∅ from h)
    obtain ⟨l,hl⟩ := ih j hj
    obtain ⟨a,b⟩ := (in_leaf T).mp hl
    exact ⟨l,(in_leaf T).mpr ⟨atr T (kidanc T hj) a,b⟩⟩

lemma has_lowest : ∃ i, Lowest T i := by
  let F := univ.filter (small T)
  have h : BV T 0 = univ := by ext; simp [azero]
  have z : esc T 0 = ∅ := by simp [esc,h]
  have e : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [small,z]⟩⟩
  refine ⟨F.max' e,(mem_filter.mp (max'_mem F e)).2,?_⟩
  intro j a d
  by_contra! b
  exact (lt_of_le_of_ne (ale T a) d).not_ge (le_max' F j (mem_filter.mpr ⟨mem_univ _,b⟩))

lemma escape_iff : x ∈ esc T i ↔
    ∃ l ∈ leaves T i, x ∈ R T l ∧ home T x < i := by
  constructor
  · intro h
    obtain ⟨r,d⟩ := mem_sdiff.mp h
    obtain ⟨l,hl,hx⟩ := mem_biUnion.mp r
    refine ⟨l,hl,hx,?_⟩
    by_contra! b
    exact d ((mBV T).mpr (acmp T ((in_leaf T).mp hl).1 (hanc T (rex T hx)) b))
  rintro ⟨l,hl,hx,hn⟩
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,hl,hx⟩,fun a => hn.not_ge (ale T ((mBV T).mp a))⟩

lemma esc_path (e : x ∈ esc T i) :
    ∃ l ∈ track T i, x ∈ R T l ∧ home T x < i := by
  obtain ⟨l,hl,hx,h⟩ := (escape_iff T).mp e
  obtain ⟨a,b⟩ := (in_leaf T).mp hl
  exact ⟨l,(track_iff T).mpr ⟨b,a,x,mem_inter.mpr ⟨hx,btw T (rex T hx) a h.le⟩⟩,hx,h⟩

lemma low_track (s : Lowest T a) (h : Anc T a i) : (track T i).Nonempty := by
  by_cases hl : Leaf T i
  · rw [track_self T hl]; exact singleton_nonempty _
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show kids T i ≠ ∅ from hl)
  have b := s.2 j (atr T h (kidanc T hj)) ((ale T h).trans_lt (kidlt T hj)).ne
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide) b)
  obtain ⟨l,hl,xr,d⟩ := (escape_iff T).mp hx
  obtain ⟨g,k⟩ := (in_leaf T).mp hl
  have e : x ∈ T.C i := by
    have f := R_ancestor T (rex T xr) g d
    rw [Rkid T hj] at f
    exact (mem_inter.mp f).2
  exact ⟨l,(track_iff T).mpr ⟨k,atr T (kidanc T hj) g,x,mem_inter.mpr ⟨xr,e⟩⟩⟩

lemma escapes_above (s : Lowest T a) (h : Anc T a i) (d : a ≠ i)
    (p : track T i = {l}) (_f : First T l x) :
    ∃ y ∈ R T l, x ≠ y ∧ home T y < i := by
  have q := s.2 i h d
  have z : 0 < ((esc T i).erase x).card := by
    by_cases e : x ∈ esc T i
    · have := card_erase_add_one e; omega
    rw [erase_eq_of_notMem e]
    omega
  obtain ⟨y,hy⟩ := card_pos.mp z
  obtain ⟨e,hq⟩ := mem_erase.mp hy
  obtain ⟨l',hl',yr,b⟩ := esc_path T hq
  rw [p,mem_singleton] at hl'
  exact ⟨y,hl' ▸ yr,e.symm,b⟩

lemma book_extra (hi : Anc T a i) (hn : ¬ Leaf T i) (p : track T i = {l})
    (hx : x ∈ E T i) (g : x ∉ R T l) :
    x ∈ extra T a := by
  have e := (mE T).mp hx
  refine mem_sdiff.mpr ⟨(mBV T).mpr (by rw [e]; exact hi),?_⟩
  intro h
  rcases mem_union.mp h with b|b
  · obtain ⟨j,hj,xr⟩ := mem_biUnion.mp b
    have h := hanc T (rex T xr)
    rw [e] at h
    have t : j ∈ track T i := (track_iff T).mpr ⟨((in_leaf T).mp hj).2,h,x,
      mem_inter.mpr ⟨xr,exC T hx⟩⟩
    rw [p,mem_singleton] at t
    exact g (t ▸ xr)
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp b
  have d : j = i := ((mE T).mp xj).symm.trans e
  exact hn (d ▸ ((in_leaf T).mp hj).2)

lemma count_buds (i : Ix m) : ((buds T i).card : ℚ) =
    ∑ l ∈ leaves T i, ((E T l).card : ℚ) := by
  unfold buds;rw [card_biUnion]
  · simp
  intro j hj k hk e
  exact disjoint_left.mpr fun _ a b => e (((mE T).mp a).symm.trans ((mE T).mp b))

lemma count_roots (i : Ix m) :
    2*T.t*(leaves T i).card ≤ ((roots T i).card : ℚ) := by
  unfold roots
  rw [card_biUnion]
  · simp only [Nat.cast_sum]
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun l hl => sep_card T (leaf_nz T ((in_leaf T).mp hl).2)
  intro j hj k hk e
  exact leaf_disj T ((in_leaf T).mp hj).2 ((in_leaf T).mp hk).2 e

lemma buds_BV (i : Ix m) : buds T i ⊆ BV T i := by
  intro x hx
  obtain ⟨l,hl,xr⟩ := mem_biUnion.mp hx
  rw [mBV,(mE T).mp xr]
  exact ((in_leaf T).mp hl).1

lemma disj_rb (i : Ix m) : Disjoint (roots T i) (buds T i) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨j,hj,r⟩ := mem_biUnion.mp a
  obtain ⟨l,hl,e⟩ := mem_biUnion.mp b
  have aa := hanc T (rex T r)
  rw [(mE T).mp e] at aa
  have d := leaf_end T ((in_leaf T).mp hl).2 aa
  exact (mem_sdiff.mp e).2 (d.symm ▸ r)

lemma book_card (i : Ix m) :
    (BV T i).card + (esc T i).card = (roots T i).card + (buds T i).card + (extra T i).card := by
  let K := roots T i ∪ buds T i
  have h1 : K \ BV T i = esc T i := by
    ext x
    have h := @buds_BV n m T i x
    simp only [K,esc,mem_sdiff,mem_union]
    tauto
  have h := card_sdiff_add_card_inter K (BV T i)
  have b := card_sdiff_add_card_inter (BV T i) K
  rw [h1] at h
  rw [inter_comm] at b
  have c : K.card = (roots T i).card + (buds T i).card := card_union_of_disjoint (disj_rb T i)
  change _ = _ + _ + (BV T i \ K).card
  omega

end ToughTree
end

/-! ## B1. Counting weight once against the leaf budget -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}
variable {l a b : Ix m}

lemma wt_sum (i : Ix m) :
    ∑ j ∈ sub T i, wt T j = ((BV T i).card : ℚ) + gam T i := by
  have e (b : Ix m) : (∑ j ∈ sub T b, wt T j) =
      (∑ j ∈ sub T b, ((E T j).card : ℚ)) + gam T b := by
    induction b using revInd T with
    | step b ih =>
      rw [sub_sum T b (wt T),sub_sum T b (fun j => ((E T j).card : ℚ)),sum_congr rfl ih]
      rw [wt,sum_add_distrib]
      ring
  rw [e]
  have h := BV_sum T i (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [h]

def share (l i : Ix m) : ℚ := (mark T l i + solo T l i)/2

lemma share_nn (l i : Ix m) : 0 ≤ share T l i := by
  have h := wt_nn T i
  unfold share mark solo; split_ifs <;> linarith

lemma share_active (h : l ∈ track T i) : wt T i / 2 ≤ share T l i := by
  have b := wt_nn T i
  rw [share,mark,if_pos h,solo];split <;> linarith

lemma share_sum (l : Ix m) : ∑ i, share T l i = score T l + wt T l := by
  unfold share score mass load
  rw [←sum_div, sum_add_distrib,sub_zero]
  ring

lemma covered_weight (s : Lowest T a) (hi : i ∈ sub T a) :
    wt T i ≤ ∑ l ∈ leaves T a, share T l i := by
  have h := (msub T).mp hi
  obtain ⟨l,hl⟩ := low_track T s h
  have subl : track T i ⊆ leaves T a := fun _ p =>
    (in_leaf T).mpr ⟨atr T h (track_anc T p),track_leaf T p⟩
  have z : wt T i ≤ ∑ l ∈ track T i, share T l i := by
    by_cases p : track T i = {l}
    · rw [p,sum_singleton,share,mark,if_pos hl,solo,if_pos p]
      linarith
    have q : ∃ y ∈ track T i, y ≠ l := by
      by_contra! b
      apply p
      ext y
      rw [mem_singleton]
      exact ⟨b y, fun e => e.symm ▸ hl⟩
    obtain ⟨y,hy,d⟩ := q
    have w : ({y,l} : Finset (Ix m)) ⊆ track T i := by
      intro j e; simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl <;> assumption
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg w fun j _ _ => share_nn T j i)
    rw [sum_pair d]
    linarith [share_active T hl,share_active T hy]
  exact z.trans (sum_le_sum_of_subset_of_nonneg subl fun j _ _ => share_nn T j i)

lemma weight_claim (s : Lowest T a) :
    T.t*(leaves T a).card + (extra T a).card + gam T a - (esc T a).card ≤
      ∑ l ∈ leaves T a, score T l := by
  have h1 := sum_le_sum (fun j hj => covered_weight T s (i:=j) hj)
  rw [wt_sum,sum_comm] at h1
  have h2 : (∑ l ∈ leaves T a, ∑ j ∈ sub T a, share T l j) ≤
      ∑ l ∈ leaves T a, (score T l + wt T l) := by
    apply sum_le_sum
    intro l _
    rw [← share_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => share_nn T l j)
  have h := h1.trans h2
  have k : ∑ l ∈ leaves T a, wt T l = ((buds T a).card : ℚ) + T.t*(leaves T a).card := by
    have e : ∑ l ∈ leaves T a, wt T l = ∑ l ∈ leaves T a, (((E T l).card : ℚ)+T.t) :=
      sum_congr rfl fun l hl => wt_leaf T ((in_leaf T).mp hl).2
    rw [e,sum_add_distrib,←count_buds,sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_add_distrib,k] at h
  have g : ((BV T a).card : ℚ)+(esc T a).card =
      ((roots T a).card : ℚ)+(buds T a).card+(extra T a).card := by
    exact_mod_cast book_card T a
  linarith [count_roots T a]

def high (a : Ix m) := (leaves T a).filter (fun l => T.t ≤ score T l)
def owns (a l : Ix m) :=
  ∃ w ∈ extra T a, track T (home T w) = {l}
def missed (a : Ix m) := (high T a).filter (fun l => ¬owns T a l)

lemma high_bound (a : Ix m) :
    (high T a).card ≤ (extra T a).card + (missed T a).card := by
  let O := (high T a) \ missed T a
  have eo (l : Ix m) (h : l ∈ O) : ∃ w, w ∈ extra T a ∧ track T (home T w) = {l} := by
    obtain ⟨hl,hm⟩ := mem_sdiff.mp h
    by_contra d
    exact hm (mem_filter.mpr ⟨hl,d⟩)
  obtain ⟨u,hu⟩ := E_ne T a
  have : Nonempty (Fin n) := ⟨u⟩
  choose! F hF using eo
  have d : O.card ≤ (extra T a).card := by
    apply card_le_card_of_injOn F
    · intro l hl;exact (hF l hl).1
    intro l hl j hj e
    have f := (hF l hl).2
    rw [e,(hF j hj).2] at f
    exact (singleton_inj.mp f).symm
  have hh : O.card + (missed T a).card = (high T a).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end ToughTree
end

/-! ## B2. Assigning exceptions and closing the count -/
noncomputable section
open Classical Finset OMA.S_arxiv_2603_05100
namespace ToughTree
variable {n m : ℕ} (T : Tr n m) {i j k : Ix m} {x y : Fin n}
variable {X Y U V Z : Finset (Fin n)}
variable {l a b : Ix m}

lemma missed_case (s : Lowest T a) (m : l ∈ missed T a) :
    a ≠ 0 ∧ l ∈ track T a ∧
      (track T a = {l} ∨ ∃ x ∈ esc T a, x ∈ R T l) := by
  obtain ⟨g,d⟩ := mem_filter.mp m
  obtain ⟨h,b⟩ := mem_filter.mp g
  obtain ⟨anc,hl⟩ := (in_leaf T).mp h
  obtain ⟨x,xr,first⟩ := anchor T hl
  have f : First T l x := ⟨xr,first⟩
  by_cases low : home T x < a
  · have n : a ≠ 0 := fun e => low.not_ge (e ▸ Fin.zero_le _)
    have u := (track_iff T).mpr ⟨hl,anc,x,mem_inter.mpr ⟨xr,btw T (rex T xr) anc low.le⟩⟩
    exact ⟨n,u,.inr ⟨x,(escape_iff T).mpr ⟨l,h,xr,low⟩,xr⟩⟩
  let F := univ.filter fun j => track T j = {l} ∧ 0 < wt T j
  have hf : F.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,track_self T hl,by
    linarith [leaf_weight T hl,T.ht]⟩⟩
  let c := F.min' hf
  obtain ⟨p,w⟩ := (mem_filter.mp (min'_mem F hf)).2
  have pc : l ∈ track T c := solo_mem T p
  have cl := track_anc T pc
  have ac : Anc T a c := acmp T anc cl ((le_of_not_gt low).trans (first_low T f pc))
  have hc : c = l ∨ 0 < wt T c ∧ E T c ⊆ R T l := by
    by_cases b : c = l
    · exact .inl b
    refine .inr ⟨w,?_⟩
    intro y hy
    by_contra g
    have q : ¬Leaf T c := fun lc => b (leaf_end T lc cl)
    have yx := book_extra T ac q p hy g
    apply d
    exact ⟨y,yx,by rw [(mE T).mp hy];exact p⟩
  by_cases ce : a = c
  · rw [ce]
    refine ⟨?_,pc,.inl p⟩
    intro ez
    rcases hc with e|⟨_,u⟩
    · exact leaf_nz T hl (e.symm.trans ez)
    have u' : T.C 0 ⊆ R T l := by rw [ez] at u;simpa [E,R] using u
    exact T.inc 0 l (leaf_nz T hl).symm (u'.trans (rex T))
  obtain ⟨y,yr,e,ly⟩ := escapes_above T s ac ce p f
  apply (not_lt_of_ge b (charge_pair T hl f yr e cl hc ly ?_)).elim
  intro j _ q
  unfold solo;split
  next eq =>
    have hn : ¬0 < wt T j := fun z => q.not_ge (min'_le F j (mem_filter.mpr ⟨mem_univ _,eq,z⟩))
    exact le_antisymm (le_of_not_gt hn) (wt_nn T j)
  rfl

lemma missed_bound (s : Lowest T a) : (missed T a).card ≤ 1 := by
  apply card_le_one.mpr
  intro l hl j hj
  obtain ⟨_,u,h₁⟩ := missed_case T s hl
  obtain ⟨_,v,h₂⟩ := missed_case T s hj
  rcases h₁ with p|⟨x,hx,lx⟩
  · rw [p,mem_singleton] at v
    exact v.symm
  rcases h₂ with p|⟨y,hy,jy⟩
  · rw [p,mem_singleton] at u;exact u
  have e : x = y := card_le_one.mp s.1 x hx y hy
  by_contra d
  exact disjoint_left.mp (leaf_disj T (track_leaf T u) (track_leaf T v) d) lx (e.symm ▸ jy)

lemma missed_root (s : Lowest T 0) : missed T 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ h => (missed_case T s h).1 rfl

lemma score_upper (a : Ix m) :
    (∑ l ∈ leaves T a, score T l) < T.t*(leaves T a).card + (high T a).card := by
  have e : T.t*(leaves T a).card + (high T a).card =
      ∑ l ∈ leaves T a, (T.t + if T.t ≤ score T l then (1 : ℚ) else 0) := by
    rw [sum_add_distrib,←sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm]
    rfl
  rw [e]
  apply sum_lt_sum_of_nonempty (has_leaf T a)
  intro l hl
  split
  · exact score_base T ((in_leaf T).mp hl).2
  next z => simpa using (lt_of_not_ge z)

lemma impossible (T : Tr n m) : False := by
  obtain ⟨a,s⟩ := has_lowest T
  have h := (weight_claim T s).trans_lt (score_upper T a)
  have k : ((high T a).card : ℚ) ≤ (extra T a).card + ((missed T a).card : ℚ) := by
    exact_mod_cast high_bound T a
  by_cases e : a = 0
  · subst a
    have g : BV T 0 = univ := by ext; simp [azero]
    have z : esc T 0 = ∅ := by simp [esc,g]
    rw [missed_root T s,card_empty,Nat.cast_zero] at k
    rw [z,card_empty,Nat.cast_zero,gam,if_pos rfl] at h
    linarith
  have h1 : ((esc T a).card : ℚ) ≤ 1 := by
    exact_mod_cast (show (esc T a).card ≤ 1 from s.1)
  have h2 : ((missed T a).card : ℚ) ≤ 1 := by exact_mod_cast missed_bound T s
  linarith [gam_pos T e,big_t T]


end ToughTree
end

open ToughTree

theorem result : OMA.R_arxiv_2603_05100_R1.H3 := by
  intro n G t ne chord ht _ minimal
  obtain ⟨m,C,cl,edges,verts,inc,rip⟩ := ChordalAux.final G ne chord
  have h (i : Ix m) : ∃ j : Ix m, (i = 0 → j = 0) ∧ (i ≠ 0 → j < i) ∧
      ∀ k, k < i → C i ∩ C k ⊆ C j := by
    by_cases a : i = 0
    · subst i
      exact ⟨0,fun _ => rfl,fun d => (d rfl).elim,fun k e => ((Fin.zero_le _).not_gt e).elim⟩
    have hi : 0 < i.val := Nat.pos_of_ne_zero (fun e => a (Fin.ext e))
    obtain ⟨j,b,g⟩ := rip i hi
    exact ⟨j,fun d => (a d).elim,fun _ => b,g⟩
  choose p h0 hp hR using h
  exact ToughTree.impossible (n:=n) (m:=m)
    ⟨G,t,ht,minimal,C,cl,edges,verts,inc,p,h0 0 rfl,hp,hR⟩

end Child2

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_05100.main :=
by
  have obstruction := Child0.result
  have order_rule := Child1.result
  have net_case := Child2.result
  intro n G t noncomplete chordal ht minimal
  exact net_case n G t noncomplete chordal ht
    (obstruction n G t chordal ht minimal (order_rule n G noncomplete chordal)) minimal
