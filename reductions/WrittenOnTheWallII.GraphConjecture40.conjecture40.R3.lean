import FormalConjectures.WrittenOnTheWallII.GraphConjecture40
import Mathlib
/-!
# Written on the Wall II, Conjecture 40. Reduction by an ordered matching

-- Credit: @queelius
Alexander Richard Towell with Shannon (Codex, GPT-6).

The two open hypotheses concern digraphs. They strengthen the assumptions
in the bipartite reduction R2.H1.R1 by requiring that removing any nonempty
set of arcs increases the forest number of the split graph. This file shows
that they suffice for all connected graphs, including non-bipartite graphs
with arbitrarily many vertices outside a largest induced bipartite subgraph.

Take a matching of size r whose endpoints induce a bipartite graph. Orient
the pairs from the second colour class to the first. Make every other vertex
a singleton block. Arcs go from one block to another when the last vertex
of the first is adjacent to the first vertex of the second. Directed paths
then expand to ordinary paths. In the split graph each original vertex is
represented once if matched and twice otherwise. The two copies in each
singleton block are adjacent. Every original edge has a representative
between its two fibres because the two sets of matched endpoints are
independent. If a split forest omits d vertices, discard their images and
contract the complete surviving pairs. This gives an induced forest of the
original graph omitting at most d vertices.

The directed bound therefore implies p + r ≤ f. Apply it to a maximum
matching inside a largest induced bipartite subgraph. By König's theorem
the latter contains an independent set of size b - r. Adding one more
vertex proves b - r + 1 ≤ f. The desired inequality follows by addition.

Adapted under Apache-2.0 from the following verified reductions.
* @babababalllla, PR #182903, for the directed induction, König's theorem,
  forest and path-cover helpers.
* @cj-55m, PR #16673, for the change of universe, the ceiling inequality
  and the independent-set argument, building on reduction R1.

The two residual directed assertions are hypotheses, not results of this file.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3
open SimpleGraph

/-- Arc-critical directed obstruction with two paths. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    3 ≤ Fintype.card V →
    (∀ P : List V, P.Nodup → P.IsChain adj → ∃ v, v ∉ P) →
    (∃ P : Fin 2 → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ u, 2 ≤ (Finset.univ.filter (fun v => adj u v)).card) →
    (∀ v, 2 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ u ∈ U, ∃ w ∉ U, adj u w) →
    (∀ u, ∃ P : Fin 2 → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj ∧ u ∉ P i) ∧ ∀ v, v ≠ u → ∃! i, v ∈ P i) →
    (∀ a b, a ≠ b →
      2 ≤ (Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v))).card) →
    (∀ a b, a ≠ b →
      2 ≤ (Finset.univ.filter (fun u => (u = a ∨ adj u a) ∧ (u = b ∨ adj u b))).card) →
    (∀ E : V → V → Prop, E < adj →
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize <
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ E u v))).largestInducedForestSize) →
    Fintype.card V + 2 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize


/-- Arc-critical directed obstruction with at least three paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (r : ℕ),
    3 ≤ r →
    (∀ v, ¬ adj v v) →
    (∃ P : Fin r → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ k < r, ¬ ∃ P : Fin k → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
    (∀ u, (Finset.univ.filter (fun v => adj u v)).card ≠ 1) →
    (∀ v, (Finset.univ.filter (fun u => adj u v)).card ≠ 1) →
    (∀ u, (Finset.univ.filter (fun v => adj u v)).card ≠ 0 ∨
          (Finset.univ.filter (fun w => adj w u)).card ≠ 0) →
    (∃ v, Relation.TransGen adj v v) →
    (∀ u, ∃ P : Fin r → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj ∧ u ∉ P i) ∧ ∀ v, v ≠ u → ∃! i, v ∈ P i) →
    (∀ E : V → V → Prop, E < adj →
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize <
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ E u v))).largestInducedForestSize) →
    Fintype.card V + r ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

section

/- ## Deleting arcs before the order induction

Minimise the arc relation among subrelations whose split forest number
does not exceed the original one. A path cover can only get harder on a
subrelation. Every proper subrelation of this minimum strictly increases
the split forest number, even if many arcs are deleted at once. -/

private lemma critical_arcs {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (F : (V → V → Prop) → ℕ) :
    ∃ D : V → V → Prop, D ≤ R ∧ F D ≤ F R ∧ ∀ E < D, F D < F E := by
  classical
  let s : Set (V → V → Prop) := {D | D ≤ R ∧ F D ≤ F R}
  obtain ⟨D, ⟨hD, hF⟩, hmin⟩ := s.toFinite.exists_minimal ⟨R, le_rfl, le_rfl⟩
  refine ⟨D, hD, hF, ?_⟩
  intro E hE
  by_contra! he
  exact hE.not_ge (hmin (show E ∈ s from ⟨hE.le.trans hD, he.trans hF⟩) hE.le)

private lemma restrict_paths {V : Type} {R D : V → V → Prop} (hD : D ≤ R)
    {r k : ℕ} (hmin : ∀ j < r, ¬ ∃ P : Fin j → List V,
       (∀ i, (P i).Nodup ∧ (P i).IsChain R) ∧ ∀ v, ∃! i, v ∈ P i)
    (hcov : ∃ P : Fin k → List V,
       (∀ i, (P i).Nodup ∧ (P i).IsChain D) ∧ ∀ v, ∃! i, v ∈ P i) :
    r ≤ k := by
  by_contra! h
  obtain ⟨P, hP, hall⟩ := hcov
  exact hmin k h ⟨P, fun i => ⟨(hP i).1,
    (hP i).2.imp (fun {a b} hab => hD a b hab)⟩, hall⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/182903 (via LTS Wiki)
private lemma card_le_largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (hS : (G.induce (S : Set α)).IsAcyclic) :
    S.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨S, hS, rfl⟩

private lemma largestInducedForestSize_le_of_forall {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (k : ℕ)
    (h : ∀ S : Finset α, (G.induce (S : Set α)).IsAcyclic → S.card ≤ k) :
    G.largestInducedForestSize ≤ k := by
  unfold SimpleGraph.largestInducedForestSize
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro v
    exact False.elim (by simpa using v.2)
  · rintro n ⟨S, hS, rfl⟩
    exact h S hS

private lemma exists_max_induced_forest {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ S : Finset α, (G.induce (S : Set α)).IsAcyclic ∧ S.card = G.largestInducedForestSize := by
  classical
  let T : Finset (Finset α) := Finset.univ.filter (fun S : Finset α => (G.induce (S : Set α)).IsAcyclic)
  have hTne : T.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro v
    exact False.elim (by simpa using v.2)
  obtain ⟨S, hST, hSmax⟩ := Finset.exists_max_image T Finset.card hTne
  have hSacyc : (G.induce (S : Set α)).IsAcyclic := (Finset.mem_filter.mp hST).2
  refine ⟨S, hSacyc, le_antisymm (card_le_largestInducedForestSize G S hSacyc) ?_⟩
  apply largestInducedForestSize_le_of_forall
  intro S' hS'
  exact hSmax S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)

private lemma isAcyclic_of_embed {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hf : Function.Injective f) (hadj : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (hH : H.IsAcyclic) : G.IsAcyclic := by
  intro v c hc
  let hom : G →g H := ⟨f, fun {u w} h => hadj u w h⟩
  have hmap : (c.map hom).IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [Walk.edges_map]
      exact hc.isTrail.edges_nodup.map (Sym2.map.injective hf)
    · intro hnil
      have hlen : (c.map hom).length = 0 := by simp [hnil]
      rw [Walk.length_map] at hlen
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    · rw [Walk.support_map, ← List.map_tail]
      exact hc.support_nodup.map hf
  exact hH (c.map hom) hmap

private lemma cycle_exists_two_adj {α : Type*} {G : SimpleGraph α} {u : α}
    (c : G.Walk u u) (hc : c.IsCycle) :
    ∀ x ∈ c.support, ∃ y₁ y₂ : α,
      y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ y₁ ≠ y₂ ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  intro x hx
  obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  by_cases hi0 : i = 0
  · subst hi0
    have hxu : x = u := by simpa using hxi.symm
    subst hxu
    refine ⟨c.snd, c.penultimate, ?_, ?_, hc.snd_ne_penultimate, ?_, ?_⟩
    · exact Walk.getVert_mem_support c 1
    · exact Walk.getVert_mem_support c (c.length - 1)
    · have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
      simpa using h1
    · have h2 := Walk.adj_getVert_succ c (by omega : c.length - 1 < c.length)
      have hsub : c.length - 1 + 1 = c.length := by omega
      rw [hsub, Walk.getVert_length] at h2
      exact h2.symm
  · by_cases hil : i = c.length
    · subst hil
      have hxu : x = u := by simpa [Walk.getVert_length] using hxi.symm
      subst hxu
      refine ⟨c.snd, c.penultimate, ?_, ?_, hc.snd_ne_penultimate, ?_, ?_⟩
      · exact Walk.getVert_mem_support c 1
      · exact Walk.getVert_mem_support c (c.length - 1)
      · have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
        simpa using h1
      · have h2 := Walk.adj_getVert_succ c (by omega : c.length - 1 < c.length)
        have hsub : c.length - 1 + 1 = c.length := by omega
        rw [hsub, Walk.getVert_length] at h2
        exact h2.symm
    · have hilt : i < c.length := lt_of_le_of_ne hi hil
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      refine ⟨c.getVert (i - 1), c.getVert (i + 1),
        Walk.getVert_mem_support c (i - 1), Walk.getVert_mem_support c (i + 1),
        hc.getVert_sub_one_ne_getVert_add_one hi, ?_, ?_⟩
      · have h1 := Walk.adj_getVert_succ c (by omega : i - 1 < c.length)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub, hxi] at h1
        exact h1.symm
      · have h2 := Walk.adj_getVert_succ c hilt
        rw [hxi] at h2
        exact h2

private lemma cycle_exists_three_verts {α : Type*} {G : SimpleGraph α} {u : α}
    (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ x₁ x₂ x₃ : α,
      x₁ ∈ c.support ∧ x₂ ∈ c.support ∧ x₃ ∈ c.support ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have hlen3 := hc.three_le_length
  refine ⟨c.getVert 0, c.getVert 1, c.getVert 2,
    Walk.getVert_mem_support c 0, Walk.getVert_mem_support c 1, Walk.getVert_mem_support c 2,
    ?_, ?_, ?_⟩
  · intro h
    have := hc.getVert_injOn' (by simp) (by simp; omega) h
    omega
  · intro h
    have := hc.getVert_injOn' (by simp) (by simp; omega) h
    omega
  · intro h
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) h
    omega

private lemma isAcyclic_of_max_deg_le_one {α : Type*} (G : SimpleGraph α)
    (hdeg : ∀ x a b, G.Adj x a → G.Adj x b → a = b) : G.IsAcyclic := by
  intro u c hc
  obtain ⟨y₁, y₂, _, _, hne, h1, h2⟩ := cycle_exists_two_adj c hc u (Walk.start_mem_support c)
  exact hne (hdeg u y₁ y₂ h1 h2)

private lemma isAcyclic_insert_deg_le_one {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (v : α)
    (hS : (G.induce (S : Set α)).IsAcyclic)
    (hdeg : ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b) :
    (G.induce ((insert v S : Finset α) : Set α)).IsAcyclic := by
  intro u c hc
  by_cases hv : (⟨v, by simp⟩ : (insert v S : Finset α)) ∈ c.support
  · obtain ⟨y₁, y₂, _, _, hne, h1, h2⟩ := cycle_exists_two_adj c hc ⟨v, by simp⟩ hv
    have hy1_ne : y₁.1 ≠ v := (G.ne_of_adj h1).symm
    have hy2_ne : y₂.1 ≠ v := (G.ne_of_adj h2).symm
    have hy1S : y₁.1 ∈ S := (Finset.mem_insert.mp (Finset.mem_coe.mp y₁.2)).resolve_left hy1_ne
    have hy2S : y₂.1 ∈ S := (Finset.mem_insert.mp (Finset.mem_coe.mp y₂.2)).resolve_left hy2_ne
    exact hne (Subtype.ext (hdeg y₁.1 hy1S y₂.1 hy2S h1 h2))
  · have hmemS : ∀ w ∈ c.support, w.1 ∈ S := by
      intro w hw
      have hwne : w.1 ≠ v := by
        intro heq
        apply hv
        have : w = ⟨v, by simp⟩ := Subtype.ext heq
        rwa [← this]
      exact (Finset.mem_insert.mp (Finset.mem_coe.mp w.2)).resolve_left hwne
    have hl : ∀ {a b : (insert v S : Finset α)}
        (w : (G.induce ((insert v S : Finset α) : Set α)).Walk a b)
        (hw : ∀ z ∈ w.support, z.1 ∈ S),
        ∃ w' : (G.induce (S : Set α)).Walk
            ⟨a.1, hw a (Walk.start_mem_support w)⟩
            ⟨b.1, hw b (Walk.end_mem_support w)⟩,
          w'.support.map Subtype.val = w.support.map Subtype.val ∧
          w'.edges.map (Sym2.map Subtype.val) = w.edges.map (Sym2.map Subtype.val) ∧
          w'.length = w.length := by
      intro a b w
      induction w with
      | nil =>
        intro _
        exact ⟨Walk.nil, rfl, rfl, rfl⟩
      | @cons x y z hadj rest ih =>
        intro hw
        have hrest : ∀ q ∈ rest.support, q.1 ∈ S := fun q hq => hw q (List.mem_cons_of_mem x hq)
        obtain ⟨r', hsup, hedg, hlen⟩ := ih hrest
        have hadj' : (G.induce (S : Set α)).Adj
            ⟨x.1, hw x (Walk.start_mem_support (Walk.cons hadj rest))⟩
            ⟨y.1, hrest y (Walk.start_mem_support rest)⟩ := hadj
        refine ⟨Walk.cons hadj' r', ?_, ?_, ?_⟩
        · simp [hsup]
        · simp [hedg]
        · simp [hlen]
    obtain ⟨w', hsup, hedg, hlen⟩ := hl c hmemS
    have hw'cyc : w'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hnd : (c.edges.map (Sym2.map Subtype.val)).Nodup :=
          hc.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← hedg] at hnd
        exact List.Nodup.of_map _ hnd
      · intro hnil
        have hw0 : w'.length = 0 := by simp [hnil]
        rw [hlen] at hw0
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hw0
      · have hnd : (c.support.tail.map Subtype.val).Nodup :=
          hc.support_nodup.map Subtype.val_injective
        have htail : w'.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
          simpa [List.map_tail] using congrArg List.tail hsup
        rw [← htail] at hnd
        exact List.Nodup.of_map _ hnd
    exact hS w' hw'cyc

private lemma isAcyclic_induce_star_add {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (I : Finset α) (v₀ : α)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (G.induce ((insert v₀ I : Finset α) : Set α)).IsAcyclic := by
  intro u c hc
  obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, h12, h13, h23⟩ := cycle_exists_three_verts c hc
  have honly : ∀ w ∈ c.support, w.1 = v₀ := by
    intro w hw
    by_contra hwne
    have hwI : w.1 ∈ I := (Finset.mem_insert.mp (by simpa using w.2)).resolve_left hwne
    obtain ⟨y₁, y₂, _, _, hne, h1, h2⟩ := cycle_exists_two_adj c hc w hw
    have hy1 : y₁.1 = v₀ := by
      by_contra h1ne
      have hy1I : y₁.1 ∈ I := (Finset.mem_insert.mp (by simpa using y₁.2)).resolve_left h1ne
      exact hI w.1 hwI y₁.1 hy1I h1
    have hy2 : y₂.1 = v₀ := by
      by_contra h2ne
      have hy2I : y₂.1 ∈ I := (Finset.mem_insert.mp (by simpa using y₂.2)).resolve_left h2ne
      exact hI w.1 hwI y₂.1 hy2I h2
    exact hne (Subtype.ext (hy1.trans hy2.symm))
  exact h12 (Subtype.ext ((honly x₁ hx1).trans (honly x₂ hx2).symm))

/- ### Section 2: Konig Theorem for Finite Bipartite Relations -/

private lemma konig_bipartite {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R] :
    ∃ (M : Finset (α × β)) (A : Finset α) (B : Finset β),
      (∀ p ∈ M, R p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ a b, R a b → a ∈ A ∨ b ∈ B) ∧
      M.card = A.card + B.card := by
  let covers : Finset (Finset α × Finset β) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => ∀ a b, R a b → a ∈ p.1 ∨ b ∈ p.2)
  have hne : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    intro a _ _
    exact Or.inl (Finset.mem_univ a)
  obtain ⟨⟨A, B⟩, hABmem, hABmin⟩ :=
    Finset.exists_min_image covers (fun p => p.1.card + p.2.card) hne
  have hcov : ∀ a b, R a b → a ∈ A ∨ b ∈ B := (Finset.mem_filter.mp hABmem).2
  have hmin : ∀ (A' : Finset α) (B' : Finset β),
      (∀ a b, R a b → a ∈ A' ∨ b ∈ B') → A.card + B.card ≤ A'.card + B'.card := by
    intro A' B' h'
    exact hABmin (A', B') (Finset.mem_filter.mpr ⟨by simp, h'⟩)
  -- Hall condition on A into Bᶜ
  have hHallA : ∀ s : Finset {a : α // a ∈ A},
      s.card ≤ (s.biUnion (fun a => Bᶜ.filter (fun b => R a.1 b))).card := by
    intro s
    let S : Finset α := s.image Subtype.val
    let N : Finset β := s.biUnion (fun a => Bᶜ.filter (fun b => R a.1 b))
    have hSA : S ⊆ A := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      exact x.2
    have hS_card : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hdisj : Disjoint B N := by
      rw [Finset.disjoint_left]
      intro b hbB hbN
      rcases Finset.mem_biUnion.mp hbN with ⟨_, _, hb⟩
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hb).1) hbB
    have hcov' : ∀ a b, R a b → a ∈ A \ S ∨ b ∈ B ∪ N := by
      intro a b hab
      by_cases hbB : b ∈ B
      · exact Or.inr (Finset.mem_union_left N hbB)
      · have haA : a ∈ A := (hcov a b hab).resolve_right hbB
        by_cases haS : a ∈ S
        · rcases Finset.mem_image.mp haS with ⟨x, hxs, hxa⟩
          refine Or.inr (Finset.mem_union_right B ?_)
          exact Finset.mem_biUnion.mpr ⟨x, hxs,
            Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hbB, hxa.symm ▸ hab⟩⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨haA, haS⟩)
    have hle := hmin (A \ S) (B ∪ N) hcov'
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSA, Finset.card_union_of_disjoint hdisj] at hle
    have hSc : S.card ≤ A.card := Finset.card_le_card hSA
    change s.card ≤ N.card
    omega
  obtain ⟨g₁, hg₁_inj, hg₁_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun a : {a : α // a ∈ A} => Bᶜ.filter (fun b => R a.1 b))).mp hHallA
  -- Hall condition on B into Aᶜ
  have hHallB : ∀ s : Finset {b : β // b ∈ B},
      s.card ≤ (s.biUnion (fun b => Aᶜ.filter (fun a => R a b.1))).card := by
    intro s
    let T : Finset β := s.image Subtype.val
    let N : Finset α := s.biUnion (fun b => Aᶜ.filter (fun a => R a b.1))
    have hTB : T ⊆ B := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨x, _, rfl⟩
      exact x.2
    have hT_card : T.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hdisj : Disjoint A N := by
      rw [Finset.disjoint_left]
      intro a haA haN
      rcases Finset.mem_biUnion.mp haN with ⟨_, _, ha⟩
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp ha).1) haA
    have hcov' : ∀ a b, R a b → a ∈ A ∪ N ∨ b ∈ B \ T := by
      intro a b hab
      by_cases haA : a ∈ A
      · exact Or.inl (Finset.mem_union_left N haA)
      · have hbB : b ∈ B := (hcov a b hab).resolve_left haA
        by_cases hbT : b ∈ T
        · rcases Finset.mem_image.mp hbT with ⟨x, hxs, hxb⟩
          refine Or.inl (Finset.mem_union_right A ?_)
          exact Finset.mem_biUnion.mpr ⟨x, hxs,
            Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr haA, hxb.symm ▸ hab⟩⟩
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hbB, hbT⟩)
    have hle := hmin (A ∪ N) (B \ T) hcov'
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hTB] at hle
    have hTc : T.card ≤ B.card := Finset.card_le_card hTB
    change s.card ≤ N.card
    omega
  obtain ⟨g₂, hg₂_inj, hg₂_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun b : {b : β // b ∈ B} => Aᶜ.filter (fun a => R a b.1))).mp hHallB
  let M₁ : Finset (α × β) := A.attach.image (fun a => (a.1, g₁ a))
  let M₂ : Finset (α × β) := B.attach.image (fun b => (g₂ b, b.1))
  have hM₁_card : M₁.card = A.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y h
      exact Subtype.ext (congrArg Prod.fst h)
  have hM₂_card : M₂.card = B.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y h
      exact Subtype.ext (congrArg Prod.snd h)
  have hdisjM : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hba⟩
    have h1 : g₂ b = a.1 := congrArg Prod.fst hba
    have hnotA : g₂ b ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₂_mem b)).1
    exact hnotA (h1.symm ▸ a.2)
  refine ⟨M₁ ∪ M₂, A, B, ?_, ?_, hcov, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp (hg₁_mem a)).2
    · rcases Finset.mem_image.mp hp2 with ⟨b, _, rfl⟩
      exact (Finset.mem_filter.mp (hg₂_mem b)).2
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp1 | hp2 <;>
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · rcases Finset.mem_image.mp hp1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨a2, _, rfl⟩
      have hne : a1 ≠ a2 := fun h => hpq (by rw [h])
      exact ⟨fun h => hne (Subtype.ext h), fun h => hne (hg₁_inj h)⟩
    · rcases Finset.mem_image.mp hp1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨b2, _, rfl⟩
      have ha2 : g₂ b2 ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₂_mem b2)).1
      have hb1 : g₁ a1 ∉ B := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₁_mem a1)).1
      exact ⟨fun h => ha2 (by dsimp only at h; exact h ▸ a1.2),
        fun h => hb1 (by dsimp only at h; exact h.symm ▸ b2.2)⟩
    · rcases Finset.mem_image.mp hp2 with ⟨b1, _, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨a2, _, rfl⟩
      have ha1 : g₂ b1 ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₂_mem b1)).1
      have hb2 : g₁ a2 ∉ B := Finset.mem_compl.mp (Finset.mem_filter.mp (hg₁_mem a2)).1
      exact ⟨fun h => ha1 (by dsimp only at h; exact h.symm ▸ a2.2),
        fun h => hb2 (by dsimp only at h; exact h ▸ b1.2)⟩
    · rcases Finset.mem_image.mp hp2 with ⟨b1, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨b2, _, rfl⟩
      have hne : b1 ≠ b2 := fun h => hpq (by rw [h])
      exact ⟨fun h => hne (hg₂_inj h), fun h => hne (Subtype.ext h)⟩
  · rw [Finset.card_union_of_disjoint hdisjM, hM₁_card, hM₂_card]

/- ### Section 3: Split-Bipartite Digraph & Directed Path Cover Primitives -/

private lemma splitBip_adj_iff {V : Type*} (adj : V → V → Prop) (x y : V ⊕ V) :
    (SimpleGraph.fromRel (fun a b : V ⊕ V => ∃ u v, a = Sum.inl u ∧ b = Sum.inr v ∧ (u = v ∨ adj u v))).Adj x y ↔
    (∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v)) ∨
    (∃ u v, x = Sum.inr v ∧ y = Sum.inl u ∧ (u = v ∨ adj u v)) := by
  rw [SimpleGraph.fromRel_adj]
  cases x <;> cases y <;> simp

private lemma dirPathCover_mono {V : Type*} (adj : V → V → Prop) {k k' : ℕ} (hkk' : k ≤ k')
    (h : ∃ P : Fin k → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) :
    ∃ P : Fin k' → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i := by
  rcases h with ⟨P, hP, hcov⟩
  refine ⟨fun i => if hi : i.1 < k then P ⟨i.1, hi⟩ else [], ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < k
    · simpa [hi] using hP ⟨i.1, hi⟩
    · simp [hi]
  · intro v
    obtain ⟨i, hi, huniq⟩ := hcov v
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hkk'⟩, by simpa [i.2] using hi, ?_⟩
    intro j hj
    by_cases hjk : j.1 < k
    · simp only [hjk, dite_true] at hj
      have hji : j.1 = i.1 := congrArg Fin.val (huniq ⟨j.1, hjk⟩ hj)
      exact Fin.ext hji
    · simp [hjk] at hj

private lemma dirPathCover_card {V : Type*} [Fintype V] (adj : V → V → Prop) :
    ∃ P : Fin (Fintype.card V) → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun i => [e.symm i], ?_, ?_⟩
  · intro i
    exact ⟨List.nodup_singleton _, List.isChain_singleton _⟩
  · intro v
    refine ⟨e v, by simp, ?_⟩
    intro j hj
    simp only [List.mem_singleton] at hj
    rw [hj, e.apply_symm_apply]

private lemma exists_min_dirPathCover {V : Type*} [Fintype V] (adj : V → V → Prop) :
    ∃ r : ℕ, r ≤ Fintype.card V ∧
      (∃ P : Fin r → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) ∧
      (∀ k < r, ¬ ∃ P : Fin k → List V,
        (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Fin n → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i :=
    ⟨Fintype.card V, dirPathCover_card adj⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (dirPathCover_card adj),
    Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩

private lemma dirPathCover_flip_iff {V : Type*} (adj : V → V → Prop) (k : ℕ) :
    (∃ P : Fin k → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain (fun u v => adj v u)) ∧ ∀ v, ∃! i, v ∈ P i) ↔
    (∃ P : Fin k → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) := by
  constructor <;> rintro ⟨P, hP, hcov⟩ <;> refine ⟨fun i => (P i).reverse, ?_, ?_⟩
  · intro i
    exact ⟨List.nodup_reverse.mpr (hP i).1, List.isChain_reverse.mpr (hP i).2⟩
  · intro v
    simpa [List.mem_reverse] using hcov v
  · intro i
    exact ⟨List.nodup_reverse.mpr (hP i).1, List.isChain_reverse.mpr (hP i).2⟩
  · intro v
    simpa [List.mem_reverse] using hcov v

private lemma splitBip_forest_flip {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) :
    (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj v u))).largestInducedForestSize =
    (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  let G1 := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj v u))
  let G2 := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  have h12 : ∀ x y : V ⊕ V, G1.Adj x y ↔ G2.Adj (Sum.swap x) (Sum.swap y) := by
    intro x y
    rw [splitBip_adj_iff, splitBip_adj_iff]
    cases x <;> cases y <;> simp [eq_comm]
  have hswap_inj : Function.Injective (Sum.swap : V ⊕ V → V ⊕ V) :=
    fun a b h => by cases a <;> cases b <;> simpa using h
  apply le_antisymm
  · apply largestInducedForestSize_le_of_forall
    intro S hS
    let S' : Finset (V ⊕ V) := S.image Sum.swap
    have hcard : S'.card = S.card := Finset.card_image_of_injective S hswap_inj
    rw [← hcard]
    apply card_le_largestInducedForestSize
    refine isAcyclic_of_embed
      (fun z : (S' : Set (V ⊕ V)) => (⟨Sum.swap z.1, by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp z.2) with ⟨w, hw, hwz⟩
        simpa [← hwz] using hw⟩ : (S : Set (V ⊕ V))))
      (fun x y h => Subtype.ext (hswap_inj (congrArg Subtype.val h)))
      (fun x y h => by
        change G2.Adj x.1 y.1 at h
        exact (h12 (Sum.swap x.1) (Sum.swap y.1)).mpr (by simpa using h))
      hS
  · apply largestInducedForestSize_le_of_forall
    intro S hS
    let S' : Finset (V ⊕ V) := S.image Sum.swap
    have hcard : S'.card = S.card := Finset.card_image_of_injective S hswap_inj
    rw [← hcard]
    apply card_le_largestInducedForestSize
    refine isAcyclic_of_embed
      (fun z : (S' : Set (V ⊕ V)) => (⟨Sum.swap z.1, by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp z.2) with ⟨w, hw, hwz⟩
        simpa [← hwz] using hw⟩ : (S : Set (V ⊕ V))))
      (fun x y h => Subtype.ext (hswap_inj (congrArg Subtype.val h)))
      (fun x y h => by
        change G1.Adj x.1 y.1 at h
        exact (h12 x.1 y.1).mp h)
      hS

/- ### Section 4: Base Case `r = 1`, DAG Elimination, and Structural Reductions -/

private lemma splitBip_base_one {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (v₀ : V) :
    Fintype.card V + 1 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  let I : Finset (V ⊕ V) := Finset.univ.image Sum.inr
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    rw [splitBip_adj_iff] at hadj
    simp at hadj
  have hnotmem : Sum.inl v₀ ∉ I := by
    intro h
    rcases Finset.mem_image.mp h with ⟨_, _, h'⟩
    cases h'
  have hcard : (insert (Sum.inl v₀) I).card = Fintype.card V + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ]
  rw [← hcard]
  exact card_le_largestInducedForestSize G _ (isAcyclic_induce_star_add G I (Sum.inl v₀) hI)

private lemma list_isChain_transGen {V : Type*} {adj : V → V → Prop} :
    ∀ (l : List V), l.IsChain adj →
      ∀ (a b : V) (hhead : l.head? = some a) (hlast : l.getLast? = some b),
      a = b ∨ Relation.TransGen adj a b := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ hhead
    simp at hhead
  | cons x xs ih =>
    intro hch a b hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl hlast
    | cons y ys =>
      rw [List.isChain_cons_cons] at hch
      have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
      rcases ih hch.2 y b rfl hlast' with rfl | htr
      · exact Or.inr (Relation.TransGen.single hch.1)
      · exact Or.inr (Relation.TransGen.head hch.1 htr)

private lemma dag_matching_dirPathCover {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hdag : ∀ v, ¬ Relation.TransGen adj v v)
    (M : Finset (V × V))
    (hMadj : ∀ p ∈ M, adj p.1 p.2)
    (hMinj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    ∃ P : Fin (Fintype.card V - M.card) → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain (fun u v => (u, v) ∈ M) ∧ P i ≠ []) ∧
      (∀ v, ∃! i, v ∈ P i) := by
  induction M using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.sub_zero]
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨fun i => [e.symm i], ?_, ?_⟩
    · intro i
      exact ⟨List.nodup_singleton _, List.isChain_singleton _, List.cons_ne_nil _ _⟩
    · intro v
      refine ⟨e v, by simp, ?_⟩
      intro j hj
      simp only [List.mem_singleton] at hj
      rw [hj, e.apply_symm_apply]
  | @insert e M heM ih =>
    rcases e with ⟨a, b⟩
    have hMadj' : ∀ p ∈ M, adj p.1 p.2 := fun p hp => hMadj p (Finset.mem_insert_of_mem hp)
    have hMinj' : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 :=
      fun p hp q hq hne => hMinj p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hne
    obtain ⟨P, hP, hcov⟩ := ih hMadj' hMinj'
    have hab : adj a b := hMadj (a, b) (Finset.mem_insert_self _ _)
    have ha_not_fst : ∀ p ∈ M, p.1 ≠ a := by
      intro p hp h1
      have hne : p ≠ (a, b) := fun h => heM (h ▸ hp)
      exact (hMinj p (Finset.mem_insert_of_mem hp) (a, b) (Finset.mem_insert_self _ _) hne).1 h1
    have hb_not_snd : ∀ p ∈ M, p.2 ≠ b := by
      intro p hp h2
      have hne : p ≠ (a, b) := fun h => heM (h ▸ hp)
      exact (hMinj p (Finset.mem_insert_of_mem hp) (a, b) (Finset.mem_insert_self _ _) hne).2 h2
    obtain ⟨ia, hia, hia_uniq⟩ := hcov a
    obtain ⟨ib, hib, hib_uniq⟩ := hcov b
    -- Show a is the last element of P ia
    have ha_last : (P ia).getLast? = some a := by
      have hch := (hP ia).2.1
      have hmem := hia
      suffices ∀ (l : List V), l.IsChain (fun u v => (u, v) ∈ M) → a ∈ l → l.getLast? = some a by
        exact this (P ia) hch hmem
      intro l
      induction l with
      | nil => simp
      | cons x xs ihl =>
        intro hl ha
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at ha
          simp [ha]
        | cons y ys =>
          rw [List.isChain_cons_cons] at hl
          rcases List.mem_cons.mp ha with rfl | hays
          · exact False.elim (ha_not_fst (a, y) hl.1 rfl)
          · simpa using ihl hl.2 hays
    -- Show b is the head element of P ib
    have hb_head : (P ib).head? = some b := by
      have hch := (hP ib).2.1
      have hmem := hib
      suffices ∀ (l : List V), l.IsChain (fun u v => (u, v) ∈ M) → b ∈ l → l.head? = some b by
        exact this (P ib) hch hmem
      intro l
      induction l with
      | nil => simp
      | cons x xs ihl =>
        intro hl hb
        rcases List.mem_cons.mp hb with rfl | hbxs
        · rfl
        · cases xs with
          | nil => simp at hbxs
          | cons y ys =>
            rw [List.isChain_cons_cons] at hl
            have hy := ihl hl.2 hbxs
            simp only [List.head?_cons, Option.some.injEq] at hy
            exact False.elim (hb_not_snd (x, y) hl.1 hy)
    -- Show ia ≠ ib by DAG acyclicity
    have hiab : ia ≠ ib := by
      intro heq
      subst heq
      have hch_adj : (P ia).IsChain adj := (hP ia).2.1.imp (fun u v h => hMadj' (u, v) h)
      rcases list_isChain_transGen (P ia) hch_adj b a hb_head ha_last with rfl | htr
      · exact hdag b (Relation.TransGen.single hab)
      · exact hdag b (Relation.TransGen.tail htr hab)
    -- Since ia ≠ ib in Fin (|V| - |M|), we have 2 ≤ |V| - |M|, hence |M| + 1 ≤ |V|
    have hk_ge2 : 2 ≤ Fintype.card V - M.card := by
      have h1 : ia.1 < Fintype.card V - M.card := ia.2
      have h2 : ib.1 < Fintype.card V - M.card := ib.2
      have hne : ia.1 ≠ ib.1 := fun h => hiab (Fin.ext h)
      omega
    have hcard_eq : Fintype.card V - (insert (a, b) M).card = (Fintype.card V - M.card) - 1 := by
      rw [Finset.card_insert_of_notMem heM]
      omega
    -- Merge P ia and P ib by removing ib from the index set via ib.succAbove
    let k' : ℕ := Fintype.card V - M.card - 1
    have hk_succ : k' + 1 = Fintype.card V - M.card := by omega
    let eFin : Fin (Fintype.card V - (insert (a, b) M).card) ≃ Fin k' := finCongr hcard_eq
    let eSucc : Fin (k' + 1) ≃ Fin (Fintype.card V - M.card) := finCongr hk_succ
    let ib' : Fin (k' + 1) := eSucc.symm ib
    let fIdx : Fin (Fintype.card V - (insert (a, b) M).card) → Fin (Fintype.card V - M.card) :=
      fun j => eSucc (ib'.succAbove (eFin j))
    have hfIdx_inj : Function.Injective fIdx :=
      eSucc.injective.comp ((Fin.succAbove_right_injective).comp eFin.injective)
    have hfIdx_ne_ib : ∀ j, fIdx j ≠ ib := by
      intro j h
      have h' : ib'.succAbove (eFin j) = ib' := eSucc.injective (by simpa [fIdx, ib'] using h)
      exact Fin.succAbove_ne ib' (eFin j) h'
    have hfIdx_surj : ∀ i : Fin (Fintype.card V - M.card), i ≠ ib → ∃ j, fIdx j = i := by
      intro i hi
      have hi' : eSucc.symm i ≠ ib' := fun h => hi (eSucc.symm.injective h)
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hi'
      refine ⟨eFin.symm m, ?_⟩
      simp [fIdx, hm]
    let Q : Fin (Fintype.card V - (insert (a, b) M).card) → List V :=
      fun j => if fIdx j = ia then P ia ++ P ib else P (fIdx j)
    refine ⟨Q, ?_, ?_⟩
    · intro j
      dsimp only [Q]
      split_ifs with hji
      · refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨(hP ia).1, (hP ib).1, ?_⟩
          intro x hxa y hyb hxy
          subst hxy
          exact hiab ((hia_uniq ia hia ▸ (hcov x).choose_spec.2 ia hxa).trans
            ((hcov x).choose_spec.2 ib hyb).symm)
        · rw [List.isChain_append]
          refine ⟨(hP ia).2.1.imp (fun u v h => Finset.mem_insert_of_mem h),
            (hP ib).2.1.imp (fun u v h => Finset.mem_insert_of_mem h), ?_⟩
          intro x hx y hy
          rw [ha_last] at hx
          rw [hb_head] at hy
          simp only [Option.mem_def, Option.some.injEq] at hx hy
          subst hx; subst hy
          exact Finset.mem_insert_self _ _
        · intro hnil
          exact (hP ia).2.2 (List.append_eq_nil_iff.mp hnil).1
      · refine ⟨(hP (fIdx j)).1, (hP (fIdx j)).2.1.imp (fun u v h => Finset.mem_insert_of_mem h),
          (hP (fIdx j)).2.2⟩
    · intro v
      obtain ⟨iv, hiv, hiv_uniq⟩ := hcov v
      by_cases hivb : iv = ib
      · subst hivb
        obtain ⟨ja, hja⟩ := hfIdx_surj ia hiab
        refine ⟨ja, ?_, ?_⟩
        · simp [Q, hja, hiv]
        · intro j hj
          dsimp only [Q] at hj
          split_ifs at hj with hji
          · exact hfIdx_inj (hji.trans hja.symm)
          · exact False.elim (hfIdx_ne_ib j (hiv_uniq (fIdx j) hj))
      · obtain ⟨jv, hjv⟩ := hfIdx_surj iv hivb
        refine ⟨jv, ?_, ?_⟩
        · dsimp only [Q]
          split_ifs with hji
          · exact List.mem_append_left _ (hji ▸ hjv ▸ hiv)
          · exact hjv ▸ hiv
        · intro j hj
          dsimp only [Q] at hj
          split_ifs at hj with hji
          · rcases List.mem_append.mp hj with h1 | h2
            · have hia_eq : ia = iv := hiv_uniq ia h1
              exact hfIdx_inj (hji.trans (hia_eq.trans hjv.symm))
            · exact False.elim (hivb (hiv_uniq ib h2).symm)
          · exact hfIdx_inj ((hiv_uniq (fIdx j) hj).trans hjv.symm)

private lemma splitBip_dag_bound {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (r : ℕ)
    (hmin : ∀ k < r, ¬ ∃ P : Fin k → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i)
    (hdag : ∀ v, ¬ Relation.TransGen adj v v) :
    Fintype.card V + r ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  obtain ⟨M, A, B, hMadj, hMinj, hcov, hcardM⟩ := konig_bipartite adj
  obtain ⟨P, hP, hPcov⟩ := dag_matching_dirPathCover adj hdag M hMadj hMinj
  have hrle : r ≤ Fintype.card V - M.card := by
    by_contra hlt
    push Not at hlt
    exact hmin (Fintype.card V - M.card) hlt
      ⟨P, fun i => ⟨(hP i).1, (hP i).2.1.imp (fun u v h => hMadj (u, v) h)⟩, hPcov⟩
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  let F : Finset (V ⊕ V) := Aᶜ.image Sum.inl ∪ Bᶜ.image Sum.inr
  have hdisj : Disjoint (Aᶜ.image Sum.inl) (Bᶜ.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hFcard : F.card = (Fintype.card V - A.card) + (Fintype.card V - B.card) := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_compl, Finset.card_compl]
  have hFacyc : (G.induce (F : Set (V ⊕ V))).IsAcyclic := by
    apply isAcyclic_of_max_deg_le_one
    intro x a b hxa hxb
    have hedge : ∀ (z w : (F : Set (V ⊕ V))), (G.induce (F : Set (V ⊕ V))).Adj z w →
        w.1 = Sum.swap z.1 := by
      intro z w hzw
      have hzF : z.1 ∈ F := by simpa using z.2
      have hwF : w.1 ∈ F := by simpa using w.2
      rw [SimpleGraph.induce_adj, splitBip_adj_iff] at hzw
      rcases hzw with ⟨u, v, hzu, hwv, huv⟩ | ⟨u, v, hzv, hwu, huv⟩
      · have huA : u ∉ A := by
          rw [hzu] at hzF
          rcases Finset.mem_union.mp hzF with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨u', hu', h⟩
            cases h
            exact Finset.mem_compl.mp hu'
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            cases h
        have hvB : v ∉ B := by
          rw [hwv] at hwF
          rcases Finset.mem_union.mp hwF with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
            cases h
          · rcases Finset.mem_image.mp h2 with ⟨v', hv', h⟩
            cases h
            exact Finset.mem_compl.mp hv'
        have hnotadj : ¬ adj u v := fun h => (hcov u v h).elim huA hvB
        have hEq : u = v := huv.resolve_right hnotadj
        rw [hzu, hwv, hEq]
        rfl
      · have huA : u ∉ A := by
          rw [hwu] at hwF
          rcases Finset.mem_union.mp hwF with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨u', hu', h⟩
            cases h
            exact Finset.mem_compl.mp hu'
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            cases h
        have hvB : v ∉ B := by
          rw [hzv] at hzF
          rcases Finset.mem_union.mp hzF with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
            cases h
          · rcases Finset.mem_image.mp h2 with ⟨v', hv', h⟩
            cases h
            exact Finset.mem_compl.mp hv'
        have hnotadj : ¬ adj u v := fun h => (hcov u v h).elim huA hvB
        have hEq : u = v := huv.resolve_right hnotadj
        rw [hzv, hwu, hEq]
        rfl
    exact Subtype.ext ((hedge x a hxa).trans (hedge x b hxb).symm)
  have hMle : M.card ≤ Fintype.card V := by
    have hMfst : (M.image Prod.fst).card = M.card := by
      rw [Finset.card_image_iff]
      intro p hp q hq heq
      by_contra hne
      exact (hMinj p hp q hq hne).1 heq
    rw [← hMfst]
    exact (M.image Prod.fst).card_le_univ
  have hAle : A.card ≤ Fintype.card V := A.card_le_univ
  have hBle : B.card ≤ Fintype.card V := B.card_le_univ
  have hle : Fintype.card V + r ≤ F.card := by
    rw [hFcard]
    omega
  exact le_trans hle (card_le_largestInducedForestSize G F hFacyc)

private lemma splitBip_non_sc_bound {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (U : Finset V) (hUne : U.Nonempty) (hUneU : U ≠ Finset.univ)
    (hcut : ∀ u ∈ U, ∀ w ∉ U, ¬ adj u w) :
    Fintype.card V + 2 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  obtain ⟨u, hu⟩ := hUne
  have hUcne : Uᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hUneU (by simpa [Finset.compl_eq_empty_iff] using h)
  obtain ⟨w, hw⟩ := hUcne
  have hwU : w ∉ U := Finset.mem_compl.mp hw
  let L : Finset V := insert w U
  let R : Finset V := insert u Uᶜ
  let F : Finset (V ⊕ V) := L.image Sum.inl ∪ R.image Sum.inr
  have hdisj : Disjoint (L.image Sum.inl) (R.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hFcard : F.card = Fintype.card V + 2 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_insert_of_notMem hwU,
      Finset.card_insert_of_notMem (by simp [hu]),
      Finset.card_compl]
    have hUle : U.card ≤ Fintype.card V := U.card_le_univ
    omega
  rw [← hFcard]
  apply card_le_largestInducedForestSize G F
  intro z c hc
  obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, h12, h13, h23⟩ := cycle_exists_three_verts c hc
  have hsmall : ∀ q ∈ c.support, q.1 = Sum.inl w ∨ q.1 = Sum.inr u := by
    intro q hq
    obtain ⟨y₁, y₂, _, _, hne, h1, h2⟩ := cycle_exists_two_adj c hc q hq
    have hqF : q.1 ∈ F := by simpa using q.2
    rcases Finset.mem_union.mp hqF with hqL | hqR
    · rcases Finset.mem_image.mp hqL with ⟨a, haL, hqa⟩
      by_cases haw : a = w
      · exact Or.inl (hqa.symm.trans (congrArg Sum.inl haw))
      · have haU : a ∈ U := (Finset.mem_insert.mp haL).resolve_left haw
        have hmust : ∀ y : (F : Set (V ⊕ V)), (G.induce (F : Set (V ⊕ V))).Adj q y → y.1 = Sum.inr u := by
          intro y hqy
          rw [SimpleGraph.induce_adj, splitBip_adj_iff] at hqy
          rw [← hqa] at hqy
          rcases hqy with ⟨a', b, ha', hyb, hab⟩ | ⟨_, _, h, _, _⟩
          · cases ha'
            have hyF : y.1 ∈ F := by simpa using y.2
            rw [hyb] at hyF
            have hbR : b ∈ R := by
              rcases Finset.mem_union.mp hyF with h1' | h2'
              · rcases Finset.mem_image.mp h1' with ⟨_, _, h⟩; cases h
              · rcases Finset.mem_image.mp h2' with ⟨b', hb', h⟩; cases h; exact hb'
            by_cases hbu : b = u
            · rw [hyb, hbu]
            · have hbU : b ∉ U := Finset.mem_compl.mp ((Finset.mem_insert.mp hbR).resolve_left hbu)
              rcases hab with rfl | hadj
              · exact False.elim (hbU haU)
              · exact False.elim (hcut a haU b hbU hadj)
          · cases h
        exact False.elim (hne (Subtype.ext ((hmust y₁ h1).trans (hmust y₂ h2).symm)))
    · rcases Finset.mem_image.mp hqR with ⟨b, hbR, hqb⟩
      by_cases hbu : b = u
      · exact Or.inr (hqb.symm.trans (congrArg Sum.inr hbu))
      · have hbU : b ∉ U := Finset.mem_compl.mp ((Finset.mem_insert.mp hbR).resolve_left hbu)
        have hmust : ∀ y : (F : Set (V ⊕ V)), (G.induce (F : Set (V ⊕ V))).Adj q y → y.1 = Sum.inl w := by
          intro y hqy
          rw [SimpleGraph.induce_adj, splitBip_adj_iff] at hqy
          rw [← hqb] at hqy
          rcases hqy with ⟨_, _, h, _, _⟩ | ⟨a, b', hb', hya, hab⟩
          · cases h
          · cases hb'
            have hyF : y.1 ∈ F := by simpa using y.2
            rw [hya] at hyF
            have haL : a ∈ L := by
              rcases Finset.mem_union.mp hyF with h1' | h2'
              · rcases Finset.mem_image.mp h1' with ⟨a', ha', h⟩; cases h; exact ha'
              · rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩; cases h
            by_cases haw : a = w
            · rw [hya, haw]
            · have haU : a ∈ U := (Finset.mem_insert.mp haL).resolve_left haw
              rcases hab with rfl | hadj
              · exact False.elim (hbU haU)
              · exact False.elim (hcut a haU b hbU hadj)
        exact False.elim (hne (Subtype.ext ((hmust y₁ h1).trans (hmust y₂ h2).symm)))
  rcases hsmall x₁ hx1 with h1 | h1 <;>
  rcases hsmall x₂ hx2 with h2 | h2 <;>
  rcases hsmall x₃ hx3 with h3 | h3
  · exact h12 (Subtype.ext (h1.trans h2.symm))
  · exact h12 (Subtype.ext (h1.trans h2.symm))
  · exact h13 (Subtype.ext (h1.trans h3.symm))
  · exact h23 (Subtype.ext (h2.trans h3.symm))
  · exact h23 (Subtype.ext (h2.trans h3.symm))
  · exact h13 (Subtype.ext (h1.trans h3.symm))
  · exact h12 (Subtype.ext (h1.trans h2.symm))
  · exact h12 (Subtype.ext (h1.trans h2.symm))

private lemma splitBip_twostar_out_bound {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (a b : V) (hab : a ≠ b)
    (hinter : (Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v))).card ≤ 1) :
    Fintype.card V + 2 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  let F : Finset (V ⊕ V) := ({Sum.inl a, Sum.inl b} : Finset (V ⊕ V)) ∪ Finset.univ.image Sum.inr
  have hdisj : Disjoint ({Sum.inl a, Sum.inl b} : Finset (V ⊕ V)) (Finset.univ.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    simp at h1
  have hFcard : F.card = Fintype.card V + 2 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_pair (fun h => hab (Sum.inl.inj h)),
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    omega
  rw [← hFcard]
  apply card_le_largestInducedForestSize G F
  intro z c hc
  obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3, h12, h13, h23⟩ := cycle_exists_three_verts c hc
  -- Every Sum.inr v on the cycle must have both Sum.inl a and Sum.inl b as neighbors
  have hinr_mem : ∀ q ∈ c.support, ∀ v : V, q.1 = Sum.inr v →
      v ∈ Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v)) := by
    intro q hq v hqv
    obtain ⟨y₁, y₂, _, _, hne, h1, h2⟩ := cycle_exists_two_adj c hc q hq
    have hnb : ∀ y : (F : Set (V ⊕ V)), (G.induce (F : Set (V ⊕ V))).Adj q y →
        (y.1 = Sum.inl a ∧ (a = v ∨ adj a v)) ∨ (y.1 = Sum.inl b ∧ (b = v ∨ adj b v)) := by
      intro y hqy
      rw [SimpleGraph.induce_adj, splitBip_adj_iff, hqv] at hqy
      rcases hqy with ⟨_, _, h, _, _⟩ | ⟨u, v', hv', hyu, huv⟩
      · cases h
      · cases hv'
        have hyF : y.1 ∈ F := by simpa using y.2
        rw [hyu] at hyF
        rcases Finset.mem_union.mp hyF with h1' | h2'
        · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at h1'
          rcases h1' with rfl | rfl
          · exact Or.inl ⟨hyu, huv⟩
          · exact Or.inr ⟨hyu, huv⟩
        · rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩; cases h
    rcases hnb y₁ h1 with ⟨hy1, ha1⟩ | ⟨hy1, hb1⟩ <;>
    rcases hnb y₂ h2 with ⟨hy2, ha2⟩ | ⟨hy2, hb2⟩
    · exact False.elim (hne (Subtype.ext (hy1.trans hy2.symm)))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨ha1.imp Eq.symm id, hb2.imp Eq.symm id⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨ha2.imp Eq.symm id, hb1.imp Eq.symm id⟩⟩
    · exact False.elim (hne (Subtype.ext (hy1.trans hy2.symm)))
  -- At most one Sum.inr vertex appears on c, so at least one Sum.inl vertex appears on c
  have hinr_eq : ∀ q₁ ∈ c.support, ∀ q₂ ∈ c.support, ∀ v₁ v₂,
      q₁.1 = Sum.inr v₁ → q₂.1 = Sum.inr v₂ → q₁ = q₂ := by
    intro q₁ hq1 q₂ hq2 v₁ v₂ h1 h2
    have hm1 := hinr_mem q₁ hq1 v₁ h1
    have hm2 := hinr_mem q₂ hq2 v₂ h2
    have hv12 : v₁ = v₂ := by
      by_contra hne
      have hpair : ({v₁, v₂} : Finset V) ⊆
          Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at this
      omega
    exact Subtype.ext (h1.trans (by rw [hv12, ← h2]))
  -- Pick an inl vertex on c (cannot have x₁ and x₂ both inr since x₁ ≠ x₂)
  have hex_inl : ∃ q ∈ c.support, ∃ u : V, q.1 = Sum.inl u := by
    cases h1 : x₁.1 with
    | inl u => exact ⟨x₁, hx1, u, h1⟩
    | inr v₁ =>
      cases h2 : x₂.1 with
      | inl u => exact ⟨x₂, hx2, u, h2⟩
      | inr v₂ => exact False.elim (h12 (hinr_eq x₁ hx1 x₂ hx2 v₁ v₂ h1 h2))
  obtain ⟨q, hq, u, hqu⟩ := hex_inl
  obtain ⟨y₁, y₂, hy1, hy2, hne, h1, h2⟩ := cycle_exists_two_adj c hc q hq
  have hy1_inr : ∃ v₁, y₁.1 = Sum.inr v₁ := by
    rw [SimpleGraph.induce_adj, splitBip_adj_iff, hqu] at h1
    rcases h1 with ⟨_, v₁, _, hv1, _⟩ | ⟨_, _, h, _, _⟩
    · exact ⟨v₁, hv1⟩
    · cases h
  have hy2_inr : ∃ v₂, y₂.1 = Sum.inr v₂ := by
    rw [SimpleGraph.induce_adj, splitBip_adj_iff, hqu] at h2
    rcases h2 with ⟨_, v₂, _, hv2, _⟩ | ⟨_, _, h, _, _⟩
    · exact ⟨v₂, hv2⟩
    · cases h
  obtain ⟨v₁, hv1⟩ := hy1_inr
  obtain ⟨v₂, hv2⟩ := hy2_inr
  exact hne (hinr_eq y₁ hy1 y₂ hy2 v₁ v₂ hv1 hv2)

private lemma splitBip_del_embed {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (u : V) :
    (SimpleGraph.fromRel (fun x y : {x : V // x ≠ u} ⊕ {x : V // x ≠ u} => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a.1 b.1))).largestInducedForestSize ≤
    (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))).largestInducedForestSize := by
  let V' := {x : V // x ≠ u}
  let G' := SimpleGraph.fromRel (fun x y : V' ⊕ V' => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a.1 b.1))
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))
  let emb : V' ⊕ V' → V ⊕ V := Sum.map Subtype.val Subtype.val
  have hemb_inj : Function.Injective emb := Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  apply largestInducedForestSize_le_of_forall
  intro S' hS'
  let S : Finset (V ⊕ V) := S'.image emb
  have hcard : S.card = S'.card := Finset.card_image_of_injective S' hemb_inj
  rw [← hcard]
  apply card_le_largestInducedForestSize G S
  have hpre : ∀ z : (S : Set (V ⊕ V)), ∃ w : (S' : Set (V' ⊕ V')), emb w.1 = z.1 := by
    intro z
    rcases Finset.mem_image.mp (Finset.mem_coe.mp z.2) with ⟨w, hw, hwz⟩
    exact ⟨⟨w, Finset.mem_coe.mpr hw⟩, hwz⟩
  choose g hg using hpre
  refine isAcyclic_of_embed g ?_ ?_ hS'
  · intro x y hxy
    exact Subtype.ext (by rw [← hg x, ← hg y, hxy])
  · intro x y hxy
    rw [SimpleGraph.induce_adj] at hxy ⊢
    change G.Adj x.1 y.1 at hxy
    change G'.Adj (g x).1 (g y).1
    dsimp only [G, G'] at hxy ⊢
    rw [← hg x, ← hg y, splitBip_adj_iff] at hxy
    rw [splitBip_adj_iff]
    cases hx : (g x).1 with
    | inl a =>
      cases hy : (g y).1 with
      | inl b =>
        rcases hxy with ⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩ <;> simp [emb, hx, hy] at h
      | inr b =>
        rcases hxy with ⟨u', v', h1, h2, huv⟩ | ⟨_, _, h, _, _⟩
        · simp only [emb, hx, hy, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
          subst h1; subst h2
          exact Or.inl ⟨a, b, rfl, rfl, huv.imp Subtype.ext id⟩
        · simp [emb, hx, hy] at h
    | inr a =>
      cases hy : (g y).1 with
      | inl b =>
        rcases hxy with ⟨_, _, h, _, _⟩ | ⟨u', v', h1, h2, huv⟩
        · simp [emb, hx, hy] at h
        · simp only [emb, hx, hy, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
          subst h1; subst h2
          exact Or.inr ⟨b, a, rfl, rfl, huv.imp Subtype.ext id⟩
      | inr b =>
        rcases hxy with ⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [emb, hx, hy] at h

private lemma splitBip_isolated_lift {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (u : V)
    (hout : ∀ v, ¬ adj u v) (hin : ∀ w, ¬ adj w u) :
    (SimpleGraph.fromRel (fun x y : {x : V // x ≠ u} ⊕ {x : V // x ≠ u} => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a.1 b.1))).largestInducedForestSize + 2 ≤
    (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))).largestInducedForestSize := by
  let V' := {x : V // x ≠ u}
  let G' := SimpleGraph.fromRel (fun x y : V' ⊕ V' => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a.1 b.1))
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))
  obtain ⟨S', hS'acyc, hS'card⟩ := exists_max_induced_forest G'
  let emb : V' ⊕ V' → V ⊕ V := Sum.map Subtype.val Subtype.val
  have hemb_inj : Function.Injective emb := Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let S : Finset (V ⊕ V) := S'.image emb
  have hSacyc : (G.induce (S : Set (V ⊕ V))).IsAcyclic := by
    have hpre : ∀ z : (S : Set (V ⊕ V)), ∃ w : (S' : Set (V' ⊕ V')), emb w.1 = z.1 := by
      intro z
      rcases Finset.mem_image.mp (Finset.mem_coe.mp z.2) with ⟨w, hw, hwz⟩
      exact ⟨⟨w, Finset.mem_coe.mpr hw⟩, hwz⟩
    choose g hg using hpre
    refine isAcyclic_of_embed g (fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])) ?_ hS'acyc
    intro x y hxy
    rw [SimpleGraph.induce_adj] at hxy ⊢
    change G.Adj x.1 y.1 at hxy
    change G'.Adj (g x).1 (g y).1
    dsimp only [G, G'] at hxy ⊢
    rw [← hg x, ← hg y, splitBip_adj_iff] at hxy
    rw [splitBip_adj_iff]
    cases hx : (g x).1 with
    | inl a =>
      cases hy : (g y).1 with
      | inl b =>
        rcases hxy with ⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩ <;> simp [emb, hx, hy] at h
      | inr b =>
        rcases hxy with ⟨u', v', h1, h2, huv⟩ | ⟨_, _, h, _, _⟩
        · simp only [emb, hx, hy, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
          subst h1; subst h2
          exact Or.inl ⟨a, b, rfl, rfl, huv.imp Subtype.ext id⟩
        · simp [emb, hx, hy] at h
    | inr a =>
      cases hy : (g y).1 with
      | inl b =>
        rcases hxy with ⟨_, _, h, _, _⟩ | ⟨u', v', h1, h2, huv⟩
        · simp [emb, hx, hy] at h
        · simp only [emb, hx, hy, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
          subst h1; subst h2
          exact Or.inr ⟨b, a, rfl, rfl, huv.imp Subtype.ext id⟩
      | inr b =>
        rcases hxy with ⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [emb, hx, hy] at h
  have huL_notS : Sum.inl u ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨w, _, hw⟩
    cases w with
    | inl a => exact a.2 (Sum.inl.inj hw)
    | inr a => cases hw
  have huR_notS : Sum.inr u ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨w, _, hw⟩
    cases w with
    | inl a => cases hw
    | inr a => exact a.2 (Sum.inr.inj hw)
  have hS1 : (G.induce ((insert (Sum.inl u) S : Finset (V ⊕ V)) : Set (V ⊕ V))).IsAcyclic := by
    apply isAcyclic_insert_deg_le_one G S (Sum.inl u) hSacyc
    intro a ha _ _ h1 _
    rw [splitBip_adj_iff] at h1
    rcases h1 with ⟨u', v, hu', rfl, huv⟩ | ⟨_, _, h, _, _⟩
    · cases hu'
      rcases huv with rfl | hadj
      · exact False.elim (huR_notS ha)
      · exact False.elim (hout v hadj)
    · cases h
  have hS2 : (G.induce ((insert (Sum.inr u) (insert (Sum.inl u) S) : Finset (V ⊕ V)) : Set (V ⊕ V))).IsAcyclic := by
    apply isAcyclic_insert_deg_le_one G (insert (Sum.inl u) S) (Sum.inr u) hS1
    intro a ha b hb h1 h2
    have hmust : ∀ x ∈ insert (Sum.inl u) S, G.Adj (Sum.inr u) x → x = Sum.inl u := by
      intro x hx hux
      rw [splitBip_adj_iff] at hux
      rcases hux with ⟨_, _, h, _, _⟩ | ⟨w, u', hu', rfl, hwu⟩
      · cases h
      · cases hu'
        rcases hwu with rfl | hadj
        · rfl
        · exact False.elim (hin w hadj)
    exact (hmust a ha h1).trans (hmust b hb h2).symm
  have hcard : (insert (Sum.inr u) (insert (Sum.inl u) S)).card = S'.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [huR_notS]),
      Finset.card_insert_of_notMem huL_notS,
      Finset.card_image_of_injective S' hemb_inj]
  change G'.largestInducedForestSize + 2 ≤ G.largestInducedForestSize
  rw [← hS'card, ← hcard]
  exact card_le_largestInducedForestSize G _ hS2

/- ### Section 5: Degree-1 Splice-Contraction Reduction -/

private lemma splice_flatMap_mem {V : Type*} [DecidableEq V] (u v : V) (hvu : v ≠ u)
    (l : List {x : V // x ≠ u}) (w : V) :
    w ∈ l.flatMap (fun x => if x.1 = v then [u, v] else [x.1]) ↔
      (w = u ∧ ⟨v, hvu⟩ ∈ l) ∨ (∃ h : w ≠ u, ⟨w, h⟩ ∈ l) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hxl, hwx⟩
    by_cases hxv : x.1 = v
    · simp only [hxv, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hwx
      have hxe : x = ⟨v, hvu⟩ := Subtype.ext hxv
      rcases hwx with rfl | rfl
      · exact Or.inl ⟨rfl, hxe ▸ hxl⟩
      · exact Or.inr ⟨hvu, hxe ▸ hxl⟩
    · simp only [hxv, ite_false, List.mem_singleton] at hwx
      subst hwx
      exact Or.inr ⟨x.2, hxl⟩
  · rintro (⟨rfl, hvl⟩ | ⟨hwu, hwl⟩)
    · refine ⟨⟨v, hvu⟩, hvl, ?_⟩
      simp
    · refine ⟨⟨w, hwu⟩, hwl, ?_⟩
      by_cases hwv : w = v <;> simp [hwv]

private lemma splice_flatMap_nodup {V : Type*} [DecidableEq V] (u v : V) (hvu : v ≠ u) :
    ∀ (l : List {x : V // x ≠ u}), l.Nodup →
      (l.flatMap (fun x => if x.1 = v then [u, v] else [x.1])).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    by_cases hxv : x.1 = v
    · simp only [hxv, ite_true, List.cons_append, List.nil_append, List.nodup_cons]
      have hxe : x = ⟨v, hvu⟩ := Subtype.ext hxv
      have hvxs : ⟨v, hvu⟩ ∉ xs := hxe ▸ hnd.1
      refine ⟨?_, ?_, ih hnd.2⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨hvu.symm, ?_⟩
        rw [splice_flatMap_mem u v hvu]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hvxs h
        · exact h rfl
      · rw [splice_flatMap_mem u v hvu]
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hvu h
        · exact hvxs h
    · simp only [hxv, ite_false, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      rw [splice_flatMap_mem u v hvu]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact x.2 h
      · exact hnd.1 h

private lemma splice_flatMap_isChain {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (u v : V) (huv : adj u v) :
    ∀ (l : List {x : V // x ≠ u}),
      l.IsChain (fun x y => x ≠ y ∧ if y.1 = v then adj x.1 u else adj x.1 y.1) →
      (l.flatMap (fun x => if x.1 = v then [u, v] else [x.1])).IsChain adj := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hch
    cases xs with
    | nil =>
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hxv : x.1 = v
      · simp only [hxv, ite_true, List.isChain_pair]
        exact huv
      · simp [hxv]
    | cons y ys =>
      rw [List.isChain_cons_cons] at hch
      have htail := ih hch.2
      rw [List.flatMap_cons]
      have hrest_eq : (y :: ys).flatMap (fun z => if z.1 = v then [u, v] else [z.1]) =
          (if y.1 = v then [u, v] else [y.1]) ++ ys.flatMap (fun z => if z.1 = v then [u, v] else [z.1]) :=
        List.flatMap_cons
      rw [hrest_eq] at htail ⊢
      by_cases hxv : x.1 = v <;> by_cases hyv : y.1 = v
      · simp only [hxv, hyv, ite_true, List.cons_append, List.nil_append, List.isChain_cons_cons]
        have hstep : adj v u := by
          have := hch.1.2
          simp only [hyv, ite_true, hxv] at this
          exact this
        exact ⟨huv, hstep, by simpa [hyv] using htail⟩
      · simp only [hxv, hyv, ite_true, ite_false, List.cons_append, List.nil_append, List.isChain_cons_cons]
        have hstep : adj v y.1 := by
          have := hch.1.2
          simp only [hyv, ite_false, hxv] at this
          exact this
        exact ⟨huv, hstep, by simpa [hyv] using htail⟩
      · simp only [hxv, hyv, ite_false, ite_true, List.cons_append, List.nil_append, List.isChain_cons_cons]
        have hstep : adj x.1 u := by
          have := hch.1.2
          simp only [hyv, ite_true] at this
          exact this
        exact ⟨hstep, by simpa [hyv] using htail⟩
      · simp only [hxv, hyv, ite_false, List.cons_append, List.nil_append, List.isChain_cons_cons]
        have hstep : adj x.1 y.1 := by
          have := hch.1.2
          simp only [hyv, ite_false] at this
          exact this
        exact ⟨hstep, by simpa [hyv] using htail⟩

private lemma splice_out_dirPathCover_lift {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (u v : V) (hvu : v ≠ u) (huv : adj u v) (k : ℕ)
    (hcov' : ∃ P : Fin k → List {x : V // x ≠ u},
      (∀ i, (P i).Nodup ∧
        (P i).IsChain (fun x y => x ≠ y ∧ if y.1 = v then adj x.1 u else adj x.1 y.1)) ∧
      ∀ x, ∃! i, x ∈ P i) :
    ∃ P : Fin k → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ w, ∃! i, w ∈ P i := by
  rcases hcov' with ⟨P, hP, hcov⟩
  refine ⟨fun i => (P i).flatMap (fun x => if x.1 = v then [u, v] else [x.1]), ?_, ?_⟩
  · intro i
    exact ⟨splice_flatMap_nodup u v hvu (P i) (hP i).1,
      splice_flatMap_isChain adj u v huv (P i) (hP i).2⟩
  · intro w
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨i, hi, huniq⟩ := hcov ⟨v, hvu⟩
      refine ⟨i, (splice_flatMap_mem w v hvu (P i) w).mpr (Or.inl ⟨rfl, hi⟩), ?_⟩
      intro j hj
      rcases (splice_flatMap_mem w v hvu (P j) w).mp hj with ⟨_, h⟩ | ⟨h, _⟩
      · exact huniq j h
      · exact False.elim (h rfl)
    · obtain ⟨i, hi, huniq⟩ := hcov ⟨w, hwu⟩
      refine ⟨i, (splice_flatMap_mem u v hvu (P i) w).mpr (Or.inr ⟨hwu, hi⟩), ?_⟩
      intro j hj
      rcases (splice_flatMap_mem u v hvu (P j) w).mp hj with ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim (hwu h)
      · exact huniq j h

private lemma splice_out_forest_lift {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (u v : V) (hvu : v ≠ u)
    (huniq_out : ∀ w, adj u w → w = v) :
    (SimpleGraph.fromRel (fun x y : {x : V // x ≠ u} ⊕ {x : V // x ≠ u} => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ (a ≠ b ∧ if b.1 = v then adj a.1 u else adj a.1 b.1)))).largestInducedForestSize + 1 ≤
    (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))).largestInducedForestSize := by
  let V' := {x : V // x ≠ u}
  let adj' : V' → V' → Prop := fun a b => a ≠ b ∧ if b.1 = v then adj a.1 u else adj a.1 b.1
  let G' := SimpleGraph.fromRel (fun x y : V' ⊕ V' => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj' a b))
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))
  obtain ⟨S', hS'acyc, hS'card⟩ := exists_max_induced_forest G'
  let φ : V' ⊕ V' → V ⊕ V := fun z =>
    match z with
    | Sum.inl x => Sum.inl x.1
    | Sum.inr y => Sum.inr (if y.1 = v then u else y.1)
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ h
    cases z₁ with
    | inl a =>
      cases z₂ with
      | inl b => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr b => cases h
    | inr a =>
      cases z₂ with
      | inl b => cases h
      | inr b =>
        have h' : (if a.1 = v then u else a.1) = (if b.1 = v then u else b.1) := Sum.inr.inj h
        by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
        · exact congrArg Sum.inr (Subtype.ext (ha.trans hb.symm))
        · simp only [ha, hb, ite_true, ite_false] at h'
          exact False.elim (b.2 h'.symm)
        · simp only [ha, hb, ite_true, ite_false] at h'
          exact False.elim (a.2 h')
        · simp only [ha, hb, ite_false] at h'
          exact congrArg Sum.inr (Subtype.ext h')
  let S : Finset (V ⊕ V) := S'.image φ
  have hSacyc : (G.induce (S : Set (V ⊕ V))).IsAcyclic := by
    have hpre : ∀ z : (S : Set (V ⊕ V)), ∃ w : (S' : Set (V' ⊕ V')), φ w.1 = z.1 := by
      intro z
      rcases Finset.mem_image.mp (Finset.mem_coe.mp z.2) with ⟨w, hw, hwz⟩
      exact ⟨⟨w, Finset.mem_coe.mpr hw⟩, hwz⟩
    choose g hg using hpre
    refine isAcyclic_of_embed g (fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])) ?_ hS'acyc
    intro x y hxy
    rw [SimpleGraph.induce_adj] at hxy ⊢
    change G.Adj x.1 y.1 at hxy
    change G'.Adj (g x).1 (g y).1
    dsimp only [G, G'] at hxy ⊢
    rw [← hg x, ← hg y, splitBip_adj_iff] at hxy
    rw [splitBip_adj_iff]
    cases hx : (g x).1 with
    | inl a =>
      cases hy : (g y).1 with
      | inl b =>
        rcases hxy with ⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩ <;> simp [φ, hx, hy] at h
      | inr b =>
        rcases hxy with ⟨u', v', h1, h2, huv⟩ | ⟨_, _, h, _, _⟩
        · simp only [φ, hx, hy, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
          subst h1; subst h2
          refine Or.inl ⟨a, b, rfl, rfl, ?_⟩
          by_cases hab : a = b
          · exact Or.inl hab
          · refine Or.inr ⟨hab, ?_⟩
            by_cases hbv : b.1 = v
            · simp only [hbv, ite_true] at huv ⊢
              exact huv.resolve_left a.2
            · simp only [hbv, ite_false] at huv ⊢
              exact huv.resolve_left (fun h => hab (Subtype.ext h))
        · simp [φ, hx, hy] at h
    | inr a =>
      cases hy : (g y).1 with
      | inl b =>
        rcases hxy with ⟨_, _, h, _, _⟩ | ⟨u', v', h1, h2, huv⟩
        · simp [φ, hx, hy] at h
        · simp only [φ, hx, hy, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
          subst h1; subst h2
          refine Or.inr ⟨b, a, rfl, rfl, ?_⟩
          by_cases hba : b = a
          · exact Or.inl hba
          · refine Or.inr ⟨hba, ?_⟩
            by_cases hav : a.1 = v
            · simp only [hav, ite_true] at huv ⊢
              exact huv.resolve_left b.2
            · simp only [hav, ite_false] at huv ⊢
              exact huv.resolve_left (fun h => hba (Subtype.ext h))
      | inr b =>
        rcases hxy with ⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [φ, hx, hy] at h
  have huL_notS : Sum.inl u ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨w, _, hw⟩
    cases w with
    | inl a => exact a.2 (Sum.inl.inj hw)
    | inr b => cases hw
  have hvR_notS : Sum.inr v ∉ S := by
    intro h
    rcases Finset.mem_image.mp h with ⟨w, _, hw⟩
    cases w with
    | inl a => cases hw
    | inr b =>
      have h' : (if b.1 = v then u else b.1) = v := Sum.inr.inj hw
      by_cases hbv : b.1 = v
      · simp only [hbv, ite_true] at h'
        exact hvu h'.symm
      · simp [hbv] at h'
  have hS1 : (G.induce ((insert (Sum.inl u) S : Finset (V ⊕ V)) : Set (V ⊕ V))).IsAcyclic := by
    apply isAcyclic_insert_deg_le_one G S (Sum.inl u) hSacyc
    intro a ha b hb h1 h2
    have hmust : ∀ x ∈ S, G.Adj (Sum.inl u) x → x = Sum.inr u := by
      intro x hx hux
      rw [splitBip_adj_iff] at hux
      rcases hux with ⟨u', w, hu', rfl, huw⟩ | ⟨_, _, h, _, _⟩
      · cases hu'
        rcases huw with rfl | hadj
        · rfl
        · have hwv := huniq_out w hadj
          exact False.elim (hvR_notS (hwv ▸ hx))
      · cases h
    exact (hmust a ha h1).trans (hmust b hb h2).symm
  have hcard : (insert (Sum.inl u) S).card = S'.card + 1 := by
    rw [Finset.card_insert_of_notMem huL_notS, Finset.card_image_of_injective S' hφ_inj]
  change G'.largestInducedForestSize + 1 ≤ G.largestInducedForestSize
  rw [← hS'card, ← hcard]
  exact card_le_largestInducedForestSize G _ hS1

/- ### Section 6: Strong Induction Assembly for the Digraph Bound -/

private lemma digraph_forest_bound (h1 : H1) (h2 : H2) :
    ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
      Fintype.card V = m →
      (∀ v, ¬ adj v v) →
      ∀ (r : ℕ),
        (∃ P : Fin r → List V, (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
        (∀ k < r, ¬ ∃ P : Fin k → List V,
          (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i) →
        m + r ≤
          (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ R _ hm hirrR r₀ _ hminR
    classical
    let F : (V → V → Prop) → ℕ := fun D =>
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ D u v))).largestInducedForestSize
    obtain ⟨adj, hsub, hf, hcritical⟩ := critical_arcs R F
    obtain ⟨r, _, hcov, hmin⟩ := exists_min_dirPathCover adj
    have hrr : r₀ ≤ r := restrict_paths hsub hminR hcov
    have hirr : ∀ v, ¬ adj v v := fun v h => hirrR v (hsub v v h)
    refine le_trans (Nat.add_le_add_left hrr m) (le_trans ?_ hf)
    dsimp only [F] at hcritical ⊢
    by_cases hr0 : r = 0
    · subst hr0
      rcases hcov with ⟨P, _, hP⟩
      have hempty : Fintype.card V = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun v => Fin.elim0 (hP v).choose⟩
      omega
    by_cases hr1 : r = 1
    · subst hr1
      have hne : Nonempty V := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hmin 0 (by omega) ⟨Fin.elim0, fun i => Fin.elim0 i, fun v => isEmptyElim v⟩
      obtain ⟨v₀⟩ := hne
      rw [← hm]
      exact splitBip_base_one adj v₀
    have hr2 : 2 ≤ r := by omega
    -- Step A: Vertex-deletion reduction
    by_cases hdel : ∀ u : V, ∃ P : Fin r → List V,
        (∀ i, (P i).Nodup ∧ (P i).IsChain adj ∧ u ∉ P i) ∧ ∀ v, v ≠ u → ∃! i, v ∈ P i
    · -- Step B: Out-degree 1 splice-contraction
      by_cases hout1 : ∀ u : V, (Finset.univ.filter (fun v => adj u v)).card ≠ 1
      · -- Step C: In-degree 1 splice-contraction (by duality)
        by_cases hin1 : ∀ v : V, (Finset.univ.filter (fun u => adj u v)).card ≠ 1
        · -- Step D: DAG elimination
          by_cases hcyc : ∃ v : V, Relation.TransGen adj v v
          · -- Step E: Isolated vertex elimination
            by_cases hiso : ∀ u : V,
                (Finset.univ.filter (fun v => adj u v)).card ≠ 0 ∨
                (Finset.univ.filter (fun w => adj w u)).card ≠ 0
            · -- Split on r = 2 vs r ≥ 3
              by_cases hreq2 : r = 2
              · subst hreq2
                -- Non-strongly-connected elimination
                by_cases hsc : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
                    ∃ u ∈ U, ∃ w ∉ U, adj u w
                · -- Derive outdeg ≥ 2, indeg ≥ 2, card ≥ 3
                  have hm2 : 2 ≤ m := by
                    by_contra hlt
                    have hle : m ≤ 1 := by omega
                    have h1cov := dirPathCover_mono adj (show Fintype.card V ≤ 1 by omega)
                      (dirPathCover_card adj)
                    exact hmin 1 (by omega) h1cov
                  have hout2 : ∀ u : V, 2 ≤ (Finset.univ.filter (fun v => adj u v)).card := by
                    intro u
                    have hneU : ({u} : Finset V) ≠ Finset.univ := by
                      intro h
                      have := congrArg Finset.card h
                      simp [hm] at this
                      omega
                    obtain ⟨a, ha, w, hw, haw⟩ := hsc {u} (Finset.singleton_nonempty u) hneU
                    rw [Finset.mem_singleton] at ha
                    subst ha
                    have hpos : 0 < (Finset.univ.filter (fun v => adj a v)).card :=
                      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩⟩
                    have hne1 := hout1 a
                    omega
                  have hin2 : ∀ v : V, 2 ≤ (Finset.univ.filter (fun u => adj u v)).card := by
                    intro v
                    have hU1 : ({v}ᶜ : Finset V).Nonempty := by
                      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
                      omega
                    have hU2 : ({v}ᶜ : Finset V) ≠ Finset.univ := by
                      intro h
                      have hvmem : v ∈ ({v}ᶜ : Finset V) := by rw [h]; exact Finset.mem_univ v
                      simp at hvmem
                    obtain ⟨u, _, w, hw, huw⟩ := hsc {v}ᶜ hU1 hU2
                    have hwv : w = v := by simpa using hw
                    subst hwv
                    have hpos : 0 < (Finset.univ.filter (fun u => adj u w)).card :=
                      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
                    have hne1 := hin1 w
                    omega
                  have hm3 : 3 ≤ Fintype.card V := by
                    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
                    obtain ⟨v₀⟩ := hne
                    have hsub : insert v₀ (Finset.univ.filter (fun v => adj v₀ v)) ⊆ Finset.univ :=
                      Finset.subset_univ _
                    have hnot : v₀ ∉ Finset.univ.filter (fun v => adj v₀ v) := by
                      simp [hirr v₀]
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at hc
                    have := hout2 v₀
                    omega
                  -- Two-star out/in elimination
                  by_cases hpairOut : ∀ a b : V, a ≠ b →
                      2 ≤ (Finset.univ.filter (fun v => (v = a ∨ adj a v) ∧ (v = b ∨ adj b v))).card
                  · by_cases hpairIn : ∀ a b : V, a ≠ b →
                        2 ≤ (Finset.univ.filter (fun u => (u = a ∨ adj u a) ∧ (u = b ∨ adj u b))).card
                    · have hnt : ∀ P : List V, P.Nodup → P.IsChain adj → ∃ v, v ∉ P := by
                        intro P hnd hch
                        by_contra hall
                        push Not at hall
                        exact hmin 1 (by omega) ⟨fun _ => P, fun _ => ⟨hnd, hch⟩,
                          fun v => ⟨0, hall v, fun j _ => Subsingleton.elim j 0⟩⟩
                      rw [← hm]
                      exact h1 V adj hirr hm3 hnt hcov hout2 hin2 hsc hdel hpairOut hpairIn hcritical
                    · push Not at hpairIn
                      obtain ⟨a, b, hab, hlt⟩ := hpairIn
                      have hfl := splitBip_forest_flip adj
                      rw [← hm, ← hfl]
                      exact splitBip_twostar_out_bound (fun u v => adj v u) a b hab (by omega)
                  · push Not at hpairOut
                    obtain ⟨a, b, hab, hlt⟩ := hpairOut
                    rw [← hm]
                    exact splitBip_twostar_out_bound adj a b hab (by omega)
                · push Not at hsc
                  obtain ⟨U, hUne, hUneU, hcut⟩ := hsc
                  rw [← hm]
                  exact splitBip_non_sc_bound adj U hUne hUneU hcut
              · have hr3 : 3 ≤ r := by omega
                rw [← hm]
                exact h2 V adj r hr3 hirr hcov hmin hout1 hin1 hiso hcyc hdel hcritical
            · -- Isolated vertex u
              push Not at hiso
              obtain ⟨u, hout0, hin0⟩ := hiso
              have hout_all : ∀ v, ¬ adj u v := by
                intro v huv
                have hmem : v ∈ Finset.univ.filter (fun v => adj u v) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
                have hpos : 0 < (Finset.univ.filter (fun v => adj u v)).card :=
                  Finset.card_pos.mpr ⟨v, hmem⟩
                omega
              have hin_all : ∀ w, ¬ adj w u := by
                intro w hwu
                have hmem : w ∈ Finset.univ.filter (fun w => adj w u) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu⟩
                have hpos : 0 < (Finset.univ.filter (fun w => adj w u)).card :=
                  Finset.card_pos.mpr ⟨w, hmem⟩
                omega
              let V' := {x : V // x ≠ u}
              let adj' : V' → V' → Prop := fun a b => adj a.1 b.1
              have hcardV' : Fintype.card V' = m - 1 := by
                have hc := Fintype.card_subtype_compl (fun x : V => x = u)
                simp only [Fintype.card_unique, hm] at hc
                exact hc
              have hmpos : 1 ≤ m := by
                rw [← hm]
                exact Fintype.card_pos_iff.mpr ⟨u⟩
              obtain ⟨r', _, hcov', hmin'⟩ := exists_min_dirPathCover adj'
              have hr'_ge : r - 1 ≤ r' := by
                by_contra hlt
                push Not at hlt
                rcases hcov' with ⟨P', hP', hP'cov⟩
                have hcov_r : ∃ P : Fin (r' + 1) → List V,
                    (∀ i, (P i).Nodup ∧ (P i).IsChain adj) ∧ ∀ v, ∃! i, v ∈ P i := by
                  refine ⟨fun i => if h : i.1 < r' then (P' ⟨i.1, h⟩).map Subtype.val else [u], ?_, ?_⟩
                  · intro i
                    by_cases h : i.1 < r'
                    · simp only [h, dite_true]
                      exact ⟨(hP' ⟨i.1, h⟩).1.map Subtype.val_injective,
                        List.isChain_map_of_isChain Subtype.val (fun _ _ hab => hab) (hP' ⟨i.1, h⟩).2⟩
                    · simp [h]
                  · intro v
                    by_cases hvu : v = u
                    · subst hvu
                      refine ⟨⟨r', Nat.lt_succ_self r'⟩, by simp, ?_⟩
                      intro j hj
                      by_cases h : j.1 < r'
                      · simp only [h, dite_true, List.mem_map] at hj
                        rcases hj with ⟨x, _, hx⟩
                        exact False.elim (x.2 hx)
                      · have hjlt : j.1 < r' + 1 := j.2
                        exact Fin.ext (show j.1 = r' by omega)
                    · obtain ⟨i, hi, huniq⟩ := hP'cov ⟨v, hvu⟩
                      refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_, ?_⟩
                      · simp only [i.2, dite_true, List.mem_map]
                        exact ⟨⟨v, hvu⟩, hi, rfl⟩
                      · intro j hj
                        by_cases h : j.1 < r'
                        · simp only [h, dite_true, List.mem_map] at hj
                          rcases hj with ⟨x, hx, hxv⟩
                          have hxe : x = ⟨v, hvu⟩ := Subtype.ext hxv
                          have hjval : j.1 = i.1 := congrArg Fin.val (huniq ⟨j.1, h⟩ (hxe ▸ hx))
                          exact Fin.ext hjval
                        · simp only [h, dite_false, List.mem_singleton] at hj
                          exact False.elim (hvu hj)
                exact hmin (r' + 1) (by omega) hcov_r
              have hih := ih (m - 1) (by omega) V' adj' hcardV' (fun x => hirr x.1) r' hcov' hmin'
              have hlift := splitBip_isolated_lift adj u hout_all hin_all
              dsimp only [V', adj'] at hih
              omega
          · -- DAG case
            push Not at hcyc
            rw [← hm]
            exact splitBip_dag_bound adj r hmin hcyc
        · -- In-degree 1 splice-contraction via duality
          push Not at hin1
          obtain ⟨v, hv1⟩ := hin1
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hv1
          have huv : adj u v := by
            have : u ∈ Finset.univ.filter (fun w => adj w v) := by rw [hu_eq]; simp
            exact (Finset.mem_filter.mp this).2
          have huniq_in : ∀ w, adj w v → w = u := by
            intro w hwv
            have : w ∈ ({u} : Finset V) := by
              rw [← hu_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
            exact Finset.mem_singleton.mp this
          have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
          let adjT : V → V → Prop := fun x y => adj y x
          let V' := {x : V // x ≠ v}
          let adj' : V' → V' → Prop := fun a b => a ≠ b ∧ if b.1 = u then adjT a.1 v else adjT a.1 b.1
          have hcardV' : Fintype.card V' = m - 1 := by
            have hc := Fintype.card_subtype_compl (fun x : V => x = v)
            simp only [Fintype.card_unique, hm] at hc
            exact hc
          have hmpos : 1 ≤ m := by
            rw [← hm]
            exact Fintype.card_pos_iff.mpr ⟨v⟩
          obtain ⟨r', _, hcov', hmin'⟩ := exists_min_dirPathCover adj'
          have hr'_ge : r ≤ r' := by
            by_contra hlt
            push Not at hlt
            have hT := splice_out_dirPathCover_lift adjT v u huv_ne huv r' hcov'
            exact hmin r' hlt ((dirPathCover_flip_iff adj r').mp hT)
          have hih := ih (m - 1) (by omega) V' adj' hcardV' (fun x h => h.1 rfl) r' hcov' hmin'
          have hlift := splice_out_forest_lift adjT v u huv_ne huniq_in
          dsimp only [V', adj', adjT] at hih hlift
          rw [splitBip_forest_flip adj] at hlift
          omega
      · -- Out-degree 1 splice-contraction
        push Not at hout1
        obtain ⟨u, hu1⟩ := hout1
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hu1
        have huv : adj u v := by
          have : v ∈ Finset.univ.filter (fun w => adj u w) := by rw [hv_eq]; simp
          exact (Finset.mem_filter.mp this).2
        have huniq_out : ∀ w, adj u w → w = v := by
          intro w huw
          have : w ∈ ({v} : Finset V) := by
            rw [← hv_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
          exact Finset.mem_singleton.mp this
        have hvu_ne : v ≠ u := fun h => hirr u (h ▸ huv)
        let V' := {x : V // x ≠ u}
        let adj' : V' → V' → Prop := fun a b => a ≠ b ∧ if b.1 = v then adj a.1 u else adj a.1 b.1
        have hcardV' : Fintype.card V' = m - 1 := by
          have hc := Fintype.card_subtype_compl (fun x : V => x = u)
          simp only [Fintype.card_unique, hm] at hc
          exact hc
        have hmpos : 1 ≤ m := by
          rw [← hm]
          exact Fintype.card_pos_iff.mpr ⟨u⟩
        obtain ⟨r', _, hcov', hmin'⟩ := exists_min_dirPathCover adj'
        have hr'_ge : r ≤ r' := by
          by_contra hlt
          push Not at hlt
          exact hmin r' hlt (splice_out_dirPathCover_lift adj u v hvu_ne huv r' hcov')
        have hih := ih (m - 1) (by omega) V' adj' hcardV' (fun x h => h.1 rfl) r' hcov' hmin'
        have hlift := splice_out_forest_lift adj u v hvu_ne huniq_out
        dsimp only [V', adj'] at hih hlift
        omega
    · -- Vertex-deletion reduction: ∃ u with p_dir(D - u) ≥ r + 1
      push Not at hdel
      obtain ⟨u, hu_no⟩ := hdel
      let V' := {x : V // x ≠ u}
      let adj' : V' → V' → Prop := fun a b => adj a.1 b.1
      have hcardV' : Fintype.card V' = m - 1 := by
        have hc := Fintype.card_subtype_compl (fun x : V => x = u)
        simp only [Fintype.card_unique, hm] at hc
        exact hc
      have hmpos : 1 ≤ m := by
        rw [← hm]
        exact Fintype.card_pos_iff.mpr ⟨u⟩
      obtain ⟨r', _, hcov', hmin'⟩ := exists_min_dirPathCover adj'
      have hr'_ge : r + 1 ≤ r' := by
        by_contra hlt
        push Not at hlt
        have hr'le : r' ≤ r := by omega
        obtain ⟨P', hP', hP'cov⟩ := dirPathCover_mono adj' hr'le hcov'
        obtain ⟨v, hvu, hno⟩ := hu_no (fun i => (P' i).map Subtype.val) (by
          intro i
          refine ⟨(hP' i).1.map Subtype.val_injective,
            List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) (hP' i).2, ?_⟩
          intro hu_mem
          rcases List.mem_map.mp hu_mem with ⟨x, _, hxu⟩
          exact x.2 hxu)
        apply hno
        obtain ⟨i, hi, huniq⟩ := hP'cov ⟨v, hvu⟩
        refine ⟨i, List.mem_map.mpr ⟨⟨v, hvu⟩, hi, rfl⟩, ?_⟩
        intro j hj
        rcases List.mem_map.mp hj with ⟨x, hx, hxv⟩
        have hxe : x = ⟨v, hvu⟩ := Subtype.ext hxv
        exact huniq j (hxe ▸ hx)
      have hih := ih (m - 1) (by omega) V' adj' hcardV' (fun x => hirr x.1) r' hcov' hmin'
      have hemb := splitBip_del_embed adj u
      dsimp only [V', adj'] at hih
      omega

/- ### Section 7: Leaf-Augmentation Path-Cover Lift and Main Reduction -/

private lemma chain_list_to_walk {α : Type*} (G : SimpleGraph α) :
    ∀ (l : List α), l ≠ [] → l.IsChain G.Adj →
      ∃ (u v : α) (p : G.Walk u v), p.support = l := by
  intro l
  induction l with
  | nil => intro h; exact False.elim (h rfl)
  | cons a xs ih =>
    intro _ hch
    cases xs with
    | nil => exact ⟨a, a, Walk.nil, rfl⟩
    | cons b ys =>
      rw [List.isChain_cons_cons] at hch
      obtain ⟨u, v, p, hp⟩ := ih (List.cons_ne_nil b ys) hch.2
      have hbu : u = b := by
        have h1 : p.support.head? = some u := by
          cases p <;> simp
        rw [hp] at h1
        simpa using h1.symm
      subst hbu
      exact ⟨a, v, Walk.cons hch.1 p, by simp [hp]⟩

private lemma pathCoverNumber_le_of_lists {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (r : ℕ) (L : Fin r → List α)
    (hL : ∀ i, (L i).Nodup ∧ (L i).IsChain G.Adj)
    (hcov : ∀ v : α, ∃! i, v ∈ L i) :
    G.pathCoverNumber ≤ r := by
  classical
  let P : Finset (Finset α) :=
    (Finset.univ.filter (fun i : Fin r => L i ≠ [])).image (fun i => (L i).toFinset)
  have hPcard : P.card ≤ r := by
    calc P.card
        ≤ (Finset.univ.filter (fun i : Fin r => L i ≠ [])).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := Fintype.card_fin r
  have hPcov : G.IsPathCover P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨i2, _, rfl⟩
      have hi12 : i1 ≠ i2 := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [List.mem_toFinset] at hv1 hv2
      obtain ⟨_, _, huniq⟩ := hcov v
      exact hi12 ((huniq i1 hv1).trans (huniq i2 hv2).symm)
    · intro v _
      obtain ⟨i, hi, _⟩ := hcov v
      have hne : L i ≠ [] := List.ne_nil_of_mem hi
      exact Finset.mem_biUnion.mpr ⟨(L i).toFinset,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩,
        List.mem_toFinset.mpr hi⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
      have hne : L i ≠ [] := (Finset.mem_filter.mp hi).2
      obtain ⟨u, v, p, hp⟩ := chain_list_to_walk G (L i) hne (hL i).2
      refine ⟨u, v, p, ?_, by rw [hp]⟩
      rw [Walk.isPath_def, hp]
      exact (hL i).1
  unfold SimpleGraph.pathCoverNumber
  exact le_trans (Nat.sInf_le ⟨P, rfl, hPcov⟩) hPcard

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/16673 (via LTS Wiki)
private lemma conjecture40_iff_nat {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ⌈(((G.pathCoverNumber : ℝ) + G.b + 1) / 2)⌉ ≤ (G.largestInducedForestSize : ℤ) ↔
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
        2 * G.largestInducedForestSize := by
  rw [Int.ceil_le, SimpleGraph.b, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  push_cast
  constructor
  · intro h
    have h' : ((G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 : ℕ) : ℝ) ≤
        ((2 * G.largestInducedForestSize : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp h'
  · intro h
    have h' : ((G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 : ℕ) : ℝ) ≤
        ((2 * G.largestInducedForestSize : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    linarith

private lemma isPathCover_map {α : Type*} {β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K)
    {P : Finset (Finset α)} (hP : G.IsPathCover P) :
    K.IsPathCover (P.image fun s => s.map e.toEquiv.toEmbedding) := by
  rcases hP with ⟨hdisj, hcov, hpaths⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hne
    rcases Finset.mem_image.mp ht1 with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨s2, hs2, rfl⟩
    have hsne : s1 ≠ s2 := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    rcases Finset.mem_map.mp hb1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_map.mp hb2 with ⟨a2, ha2, hEq⟩
    rw [e.toEquiv.toEmbedding.injective hEq] at ha2
    exact Finset.disjoint_left.mp (hdisj s1 hs1 s2 hs2 hsne) ha1 ha2
  · intro b _
    have ha : e.symm b ∈ P.biUnion id := hcov (Finset.mem_univ (e.symm b))
    rcases Finset.mem_biUnion.mp ha with ⟨s, hsP, has⟩
    refine Finset.mem_biUnion.mpr ⟨s.map e.toEquiv.toEmbedding, Finset.mem_image_of_mem _ hsP, ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm b, has, e.apply_symm_apply b⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hsP, rfl⟩
    rcases hpaths s hsP with ⟨u, v, p, hp, hs⟩
    refine ⟨e u, e v, p.map e.toHom, (Walk.isPath_map_iff_of_injective e.injective).mpr hp, ?_⟩
    ext b
    simp only [hs, Finset.mem_map, List.mem_toFinset, Walk.support_map, List.mem_map,
      RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    rfl

private lemma induce_isBipartite_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K) {s : Finset α}
    (hs : (G.induce (s : Set α)).IsBipartite) :
    (K.induce ((s.map e.toEquiv.toEmbedding : Finset β) : Set β)).IsBipartite := by
  rw [SimpleGraph.induce_isBipartite_iff_exists_coloring] at hs ⊢
  rcases hs with ⟨c, hc⟩
  refine ⟨fun b => c (e.symm b), ?_⟩
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, hb, rfl⟩
  simp only [RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, RelIso.symm_apply_apply]
  exact hc a ha b hb (e.map_rel_iff.mp huv)

private lemma induce_isAcyclic_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K) {s : Finset α}
    (hs : (G.induce (s : Set α)).IsAcyclic) :
    (K.induce ((s.map e.toEquiv.toEmbedding : Finset β) : Set β)).IsAcyclic := by
  intro v c hc
  let φ : K.induce ((s.map e.toEquiv.toEmbedding : Finset β) : Set β) →g G.induce (s : Set α) :=
    { toFun := fun x =>
        ⟨e.symm x.val, by
          rcases Finset.mem_map.mp x.prop with ⟨a, ha, hax⟩
          have : e.symm x.val = a := by
            rw [← hax]
            exact e.symm_apply_apply a
          simpa [this] using ha⟩
      map_rel' := fun {x y} hxy => e.symm.map_rel_iff.mpr hxy }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    exact e.symm.injective (congrArg Subtype.val hxy)
  exact hs (c.map φ) (hc.map hφ_inj)

private lemma iso_invariance {α : Type*} {β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {G : SimpleGraph α} {K : SimpleGraph β} (e : G ≃g K) :
    G.pathCoverNumber = K.pathCoverNumber ∧
      G.largestInducedBipartiteSubgraphSize = K.largestInducedBipartiteSubgraphSize ∧
      G.largestInducedForestSize = K.largestInducedForestSize := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SimpleGraph.pathCoverNumber
    congr 1
    ext k
    constructor
    · rintro ⟨P, rfl, hP⟩
      refine ⟨P.image fun s => s.map e.toEquiv.toEmbedding, ?_, isPathCover_map e hP⟩
      exact Finset.card_image_of_injective P (Finset.map_injective e.toEquiv.toEmbedding)
    · rintro ⟨Q, rfl, hQ⟩
      refine ⟨Q.image fun s => s.map e.symm.toEquiv.toEmbedding, ?_, isPathCover_map e.symm hQ⟩
      exact Finset.card_image_of_injective Q (Finset.map_injective e.symm.toEquiv.toEmbedding)
  · unfold SimpleGraph.largestInducedBipartiteSubgraphSize
    congr 1
    ext n
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.map e.toEquiv.toEmbedding, induce_isBipartite_map e hs, Finset.card_map _⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.map e.symm.toEquiv.toEmbedding, induce_isBipartite_map e.symm ht, Finset.card_map _⟩
  · unfold SimpleGraph.largestInducedForestSize
    congr 1
    ext n
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.map e.toEquiv.toEmbedding, induce_isAcyclic_map e hs, Finset.card_map _⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.map e.symm.toEquiv.toEmbedding, induce_isAcyclic_map e.symm ht, Finset.card_map _⟩

private lemma isAcyclic_of_all_adj_eq {W : Type*} (H : SimpleGraph W) (r : W)
    (hstar : ∀ a b : W, H.Adj a b → a = r ∨ b = r) : H.IsAcyclic := by
  intro u c hc
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ y _ h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ z _ h3 c3 =>
        have hnd : (x :: y :: c3.support).Nodup := hc.support_nodup
        rw [List.nodup_cons] at hnd
        have hx_not : x ∉ y :: c3.support := hnd.1
        have hy_nd : (y :: c3.support).Nodup := hnd.2
        rw [List.nodup_cons] at hy_nd
        have hy_not : y ∉ c3.support := hy_nd.1
        have hz_mem : z ∈ c3.support := c3.start_mem_support
        have hu_mem : u ∈ c3.support := c3.end_mem_support
        rcases hstar u x h1 with rfl | rfl
        · rcases hstar x y h2 with hxr | rfl
          · exact H.ne_of_adj h1 hxr.symm
          · exact hy_not hu_mem
        · rcases hstar y z h3 with hyx | rfl
          · exact H.ne_of_adj h2 hyx.symm
          · exact hx_not (List.mem_cons_of_mem _ hz_mem)

private lemma indep_add_one_le_forest {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected) (hn : 1 < Fintype.card W)
    (I : Finset W) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) :
    I.card + 1 ≤ H.largestInducedForestSize := by
  obtain ⟨w, hw⟩ : ∃ w : W, w ∉ I := by
    by_contra hall
    push Not at hall
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hn
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact hxy rfl
    | @cons _ z _ hxz _ => exact hind x (hall x) z (hall z) hxz
  let T : Finset W := insert w I
  have hTcard : T.card = I.card + 1 := Finset.card_insert_of_notMem hw
  have hTacyc : (H.induce (T : Set W)).IsAcyclic := by
    apply isAcyclic_of_all_adj_eq (H.induce (T : Set W)) ⟨w, Finset.mem_insert_self w I⟩
    intro a b hadj
    have ha : a.val = w ∨ a.val ∈ I := Finset.mem_insert.mp a.prop
    have hb : b.val = w ∨ b.val ∈ I := Finset.mem_insert.mp b.prop
    rcases ha with haw | haI
    · exact Or.inl (Subtype.ext haw)
    · rcases hb with hbw | hbI
      · exact Or.inr (Subtype.ext hbw)
      · exact (hind a.val haI b.val hbI hadj).elim
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card W, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨T, hTacyc, hTcard⟩

/- ## Acyclicity under projection of complete fibres

Each vertex of the projected graph is represented by an entire nonempty
clique in a forest. These cliques are singletons or pairs. Each required
edge has a representative crossing its two fibres. Deleting that edge in
the forest separates the two fibres, so the projected edge is a bridge. -/

private lemma acyclic_of_fibres {U W : Type*} (G : SimpleGraph U) (K : SimpleGraph W)
    (f : W → U)
    (hK : K.IsAcyclic)
    (hfib : ∀ i j, f i = f j → i = j ∨ K.Adj i j)
    (hlift : ∀ a b, G.Adj a b → ∃ i j, f i = a ∧ f j = b ∧ K.Adj i j) :
    G.IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  obtain ⟨i, j, hi, hj, hij⟩ := hlift a b hab
  apply isBridge_iff.mpr
  intro hpath
  let K' := K.deleteEdges {s(i, j)}
  have avoid : ∀ x y, K.Adj x y → s(f x, f y) ≠ s(a, b) → K'.Adj x y := by
    intro x y hxy hneq
    apply deleteEdges_adj.mpr
    refine ⟨hxy, ?_⟩
    intro h
    change s(x, y) = s(i, j) at h
    apply hneq
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨hi, hj⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨hj, hi⟩)
  have inside : ∀ x y, f x = f y → K'.Reachable x y := by
    intro x y he
    rcases hfib x y he with rfl | h
    · exact Reachable.refl _
    · apply (avoid x y h ?_).reachable
      intro hxy
      rcases Sym2.eq_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hab.ne (hx.symm.trans (he.trans hy))
      · exact hab.ne (hy.symm.trans (he.symm.trans hx))
  have step : ∀ x y, (G.deleteEdges {s(a, b)}).Adj x y →
      ∀ p q, f p = x → f q = y → K'.Reachable p q := by
    intro x y hxy p q hp hq
    obtain ⟨hh, hne⟩ := deleteEdges_adj.mp hxy
    obtain ⟨r, t, hr, ht, hrt⟩ := hlift _ _ hh
    have hrt' := avoid r t hrt (by rw [hr, ht]; exact hne)
    exact (inside p r (hp.trans hr.symm)).trans
      (hrt'.reachable.trans (inside t q (ht.trans hq.symm)))
  have liftWalk : ∀ x y, (G.deleteEdges {s(a, b)}).Walk x y →
      ∀ p q, f p = x → f q = y → K'.Reachable p q := by
    intro x y w
    induction w with
    | nil =>
      intro p q hp hq
      exact inside p q (hp.trans hq.symm)
    | @cons x z y hxz w ih =>
      intro p q hp hq
      obtain ⟨r, t, _, ht, _⟩ := hlift _ _ (deleteEdges_adj.mp hxz).1
      exact (step x z hxz p t hp ht).trans (ih t q ht hq)
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hK hij)
    (liftWalk a b hpath.some i j hi hj)

private lemma project_forest {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (K : SimpleGraph W)
    (f : W → V) (hfib : ∀ i j, f i = f j → i = j ∨ K.Adj i j)
    (hlift : ∀ a b, G.Adj a b → ∃ i j, f i = a ∧ f j = b ∧ K.Adj i j) :
    K.largestInducedForestSize + Fintype.card V ≤
      G.largestInducedForestSize + Fintype.card W := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_max_induced_forest K
  let T : Finset V := Finset.univ \ ((Finset.univ \ S).image f)
  have full : ∀ i, f i ∈ T → i ∈ S := by
    intro i hi
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩)
  let U : Finset W := S.filter (fun i => f i ∈ T)
  let g : ↥(U : Set W) → ↥(T : Set V) :=
    fun i => ⟨f i, (Finset.mem_filter.mp i.property).2⟩
  have liftMem : ∀ i, f i ∈ T → i ∈ U := fun i hi =>
    Finset.mem_filter.mpr ⟨full i hi, hi⟩
  have hU : (K.induce (U : Set W)).IsAcyclic := by
    let e : ↥(U : Set W) → ↥(S : Set W) :=
      fun x => ⟨x, (Finset.mem_filter.mp x.property).1⟩
    refine isAcyclic_of_embed e ?_ ?_ hS
    · intro x y h
      exact Subtype.ext (congrArg (fun i : ↥(S : Set W) => i.val) h)
    · intro x y h
      exact h
  have hT : (G.induce (T : Set V)).IsAcyclic := by
    apply acyclic_of_fibres _ _ g hU
    · intro i j hij
      rcases hfib i j (congrArg Subtype.val hij) with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    · intro a b hab
      obtain ⟨i, j, hi, hj, h⟩ := hlift a b hab
      exact ⟨⟨i, liftMem i (hi.symm ▸ a.property)⟩, ⟨j, liftMem j (hj.symm ▸ b.property)⟩,
        Subtype.ext hi, Subtype.ext hj, h⟩
  have hbound := card_le_largestInducedForestSize G T hT
  have hinj : ((Finset.univ \ S).image f).card ≤ (Finset.univ \ S).card :=
    Finset.card_image_le
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have ht : T.card + ((Finset.univ \ S).image f).card = Fintype.card V := by
    simpa only [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((Finset.univ \ S).image f))
  rw [Finset.card_univ] at hs
  omega

/- ## Ordered pairs and singleton blocks

A partition has one ordered pair of adjacent vertices per matched edge,
and one repeated endpoint per singleton. In a path we list a repeated
endpoint only once. -/

private lemma expand_blocks {V W : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : W → V)
    (hblocks : ∀ i, a i = b i ∨ G.Adj (a i) (b i))
    (hpart : ∀ v, ∃! i, v = a i ∨ v = b i)
    (D : W → W → Prop) (hD : ∀ i j, D i j → G.Adj (b i) (a j))
    (r : ℕ) (hcov : ∃ P : Fin r → List W,
      (∀ i, (P i).Nodup ∧ (P i).IsChain D) ∧ ∀ w, ∃! i, w ∈ P i) :
    G.pathCoverNumber ≤ r := by
  classical
  let block : W → List V := fun i => if a i = b i then [a i] else [a i, b i]
  have hmem : ∀ i v, v ∈ block i ↔ v = a i ∨ v = b i := by
    intro i v
    by_cases h : a i = b i <;> simp [block, h]
  have nodup : ∀ l : List W, l.Nodup → (l.flatMap block).Nodup := by
    intro l hl
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      by_cases h : a i = b i <;> simp [block, h]
    · apply List.Pairwise.imp _ hl
      intro i k hik
      apply List.disjoint_left.mpr
      intro v hvi hvk
      exact hik ((hpart v).unique ((hmem i v).mp hvi) ((hmem k v).mp hvk))
  have prepend : ∀ i (l : List V), (b i :: l).IsChain G.Adj →
      (block i ++ l).IsChain G.Adj := by
    intro i l h
    by_cases h' : a i = b i
    · simpa [block, h'] using h
    · simpa [block, h'] using List.IsChain.cons_cons ((hblocks i).resolve_left h') h
  have chain : ∀ l : List W, l.IsChain D → (l.flatMap block).IsChain G.Adj := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro h
      rw [List.flatMap_cons]
      apply prepend
      cases l with
      | nil => simp
      | cons j l =>
        obtain ⟨hij, htail⟩ := List.isChain_cons_cons.mp h
        have hh := ih htail
        rw [List.flatMap_cons] at hh ⊢
        have hm := hD i j hij
        by_cases he : a j = b j
        · simp only [block, if_pos he, List.cons_append, List.nil_append] at hh ⊢
          exact List.IsChain.cons_cons hm hh
        · simp only [block, if_neg he, List.cons_append, List.nil_append] at hh ⊢
          exact List.IsChain.cons_cons hm hh
  obtain ⟨P, hP, hall⟩ := hcov
  apply pathCoverNumber_le_of_lists G r (fun i => (P i).flatMap block)
  · exact fun i => ⟨nodup _ (hP i).1, chain _ (hP i).2⟩
  · intro v
    obtain ⟨w, hw, huw⟩ := hpart v
    obtain ⟨i, hi, hui⟩ := hall w
    refine ⟨i, List.mem_flatMap.mpr ⟨w, hi, (hmem w v).mpr hw⟩, ?_⟩
    intro j hj
    obtain ⟨z, hz, hv⟩ := List.mem_flatMap.mp hj
    rw [huw z ((hmem z v).mp hv)] at hz
    exact hui j hz

private lemma matching_bound {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (h1 : H1) (h2 : H2)
    (G : SimpleGraph V) (a b : W → V)
    (hblocks : ∀ i, a i = b i ∨ G.Adj (a i) (b i))
    (hpart : ∀ v, ∃! i, v = a i ∨ v = b i)
    (hcross : ∀ x y, G.Adj x y →
      (∃ i j, b i = x ∧ a j = y) ∨ (∃ i j, b i = y ∧ a j = x)) :
    G.pathCoverNumber + Fintype.card V ≤ G.largestInducedForestSize + Fintype.card W := by
  classical
  let D := fun i j => i ≠ j ∧ G.Adj (b i) (a j)
  let K := SimpleGraph.fromRel (fun x y : W ⊕ W =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ D u v))
  let f : W ⊕ W → V := Sum.elim b a
  have cross : ∀ i j, i = j ∨ G.Adj (b i) (a j) → K.Adj (.inl i) (.inr j) := by
    intro i j h
    apply (splitBip_adj_iff D _ _).mpr
    refine Or.inl ⟨i, j, rfl, rfl, ?_⟩
    exact or_iff_not_imp_left.mpr fun hne => ⟨hne, h.resolve_left hne⟩
  have hfib : ∀ i j, f i = f j → i = j ∨ K.Adj i j := by
    intro i j he
    have eq : ∀ x y, (f i = a x ∨ f i = b x) → (f j = a y ∨ f j = b y) → x = y := by
      intro x y hx hy
      exact (hpart (f i)).unique hx (he.symm ▸ hy)
    cases i with
    | inl i =>
      cases j with
      | inl j => exact Or.inl (congrArg Sum.inl (eq i j (.inr rfl) (.inr rfl)))
      | inr j => exact Or.inr (cross i j (.inl (eq i j (.inr rfl) (.inl rfl))))
    | inr i =>
      cases j with
      | inl j => exact Or.inr (cross j i (.inl (eq i j (.inl rfl) (.inr rfl)).symm)).symm
      | inr j => exact Or.inl (congrArg Sum.inr (eq i j (.inl rfl) (.inl rfl)))
  have hlift : ∀ x y, G.Adj x y → ∃ i j, f i = x ∧ f j = y ∧ K.Adj i j := by
    intro x y h
    rcases hcross x y h with ⟨i, j, hi, hj⟩ | ⟨i, j, hi, hj⟩
    · exact ⟨.inl i, .inr j, hi, hj, cross i j (.inr (by rw [hi, hj]; exact h))⟩
    · exact ⟨.inr j, .inl i, hj, hi, (cross i j (.inr (by rw [hi, hj]; exact h.symm))).symm⟩
  have hp := project_forest G K f hfib hlift
  rw [Fintype.card_sum] at hp
  obtain ⟨r, _, hcov, hmin⟩ := exists_min_dirPathCover D
  have hK : Fintype.card W + r ≤ K.largestInducedForestSize :=
    digraph_forest_bound h1 h2 _ W D rfl (fun i h => h.1 rfl) r hcov hmin
  have hg := expand_blocks G a b hblocks hpart D (fun _ _ h => h.2) r hcov
  omega

/- ## Apply the bound to any matching between disjoint independent sets -/

private lemma matching_on_independent_sets {V : Type} [Fintype V] [DecidableEq V]
    (h1 : H1) (h2 : H2) (G : SimpleGraph V) (L R : Finset V)
    (hdisj : Disjoint L R)
    (hindL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hindR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (M : Finset ({x : V // x ∈ L} × {y : V // y ∈ R}))
    (hadj : ∀ p ∈ M, G.Adj p.1.1 p.2.1)
    (hinj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    G.pathCoverNumber + M.card ≤ G.largestInducedForestSize := by
  classical
  let l : ↥M → V := fun p => p.val.1.val
  let r : ↥M → V := fun p => p.val.2.val
  have hl : ∀ p, l p ∈ L := fun p => p.val.1.property
  have hr : ∀ p, r p ∈ R := fun p => p.val.2.property
  have sep : ∀ p q, l p ≠ r q := by
    intro p q he
    exact Finset.disjoint_left.mp hdisj (hl p) (he.symm ▸ hr q)
  have il : Function.Injective l := by
    intro p q h
    by_contra ne
    exact (hinj p p.property q q.property (fun e => ne (Subtype.ext e))).1 (Subtype.ext h)
  have ir : Function.Injective r := by
    intro p q h
    by_contra ne
    exact (hinj p p.property q q.property (fun e => ne (Subtype.ext e))).2 (Subtype.ext h)
  let T := Finset.univ.image l ∪ Finset.univ.image r
  let S : Finset V := Finset.univ \ T
  have hcard : T.card = M.card + M.card := by
    have hdis : Disjoint (Finset.univ.image l) (Finset.univ.image r) := by
      rw [Finset.disjoint_left]
      intro v hv hw
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hv
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hw
      exact sep p q (hp.trans hq.symm)
    dsimp only [T]
    rw [Finset.card_union_of_disjoint hdis,
        Finset.card_image_of_injective _ il, Finset.card_image_of_injective _ ir,
        Finset.card_univ, Fintype.card_coe]
  let W := ↥M ⊕ ↥S
  let a : W → V := Sum.elim r Subtype.val
  let b : W → V := Sum.elim l Subtype.val
  have count : Fintype.card W + M.card = Fintype.card V := by
    have hs : S.card + T.card = Fintype.card V := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    simp only [W, Fintype.card_sum, Fintype.card_coe]
    omega
  have outside : ∀ (p : ↥M) (v : ↥S), v.val ≠ l p ∧ v.val ≠ r p := by
    intro p v
    have hn : v.val ∉ T := (Finset.mem_sdiff.mp v.property).2
    exact ⟨fun h => hn (Finset.mem_union.mpr (.inl
      (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h.symm⟩))),
      fun h => hn (Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h.symm⟩)))⟩
  have hit : ∀ v, ∃ i, v = a i ∨ v = b i := by
    intro v
    by_cases hv : v ∈ T
    · rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨p, _, e⟩ := Finset.mem_image.mp hv
        exact ⟨.inl p, .inr e.symm⟩
      · obtain ⟨p, _, e⟩ := Finset.mem_image.mp hv
        exact ⟨.inl p, .inl e.symm⟩
    · exact ⟨.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩, .inl rfl⟩
  have uniq : ∀ v i j, (v = a i ∨ v = b i) → (v = a j ∨ v = b j) → i = j := by
    intro v i j h k
    cases i with
    | inl p =>
      cases j with
      | inl q =>
        rcases h with h | h <;> rcases k with k | k
        · exact congrArg Sum.inl (ir (h.symm.trans k))
        · exact (sep q p (k.symm.trans h)).elim
        · exact (sep p q (h.symm.trans k)).elim
        · exact congrArg Sum.inl (il (h.symm.trans k))
      | inr z =>
        have hz : v = z.val := k.elim id id
        rcases h with h | h
        · exact ((outside p z).2 (hz.symm.trans h)).elim
        · exact ((outside p z).1 (hz.symm.trans h)).elim
    | inr z =>
      have hz : v = z.val := h.elim id id
      cases j with
      | inl q =>
        rcases k with k | k
        · exact ((outside q z).2 (hz.symm.trans k)).elim
        · exact ((outside q z).1 (hz.symm.trans k)).elim
      | inr t =>
        have ht : v = t.val := k.elim id id
        exact congrArg Sum.inr (Subtype.ext (hz.symm.trans ht))
  have hpart : ∀ v, ∃! i, v = a i ∨ v = b i := by
    intro v
    obtain ⟨i, hi⟩ := hit v
    exact ⟨i, hi, fun j hj => uniq v j i hj hi⟩
  have hblocks : ∀ i, a i = b i ∨ G.Adj (a i) (b i) := by
    rintro (p | z)
    · exact Or.inr (hadj p p.property).symm
    · exact Or.inl rfl
  have ha : ∀ v, v ∉ L → ∃ i, a i = v := by
    intro v hv
    obtain ⟨i, hi⟩ := hit v
    cases i with
    | inl p =>
      rcases hi with h | h
      · exact ⟨.inl p, h.symm⟩
      · exact (hv (h.symm ▸ hl p)).elim
    | inr z => exact ⟨.inr z, (show v = z.val from hi.elim id id).symm⟩
  have hb : ∀ v, v ∉ R → ∃ i, b i = v := by
    intro v hv
    obtain ⟨i, hi⟩ := hit v
    cases i with
    | inl p =>
      rcases hi with h | h
      · exact (hv (h.symm ▸ hr p)).elim
      · exact ⟨.inl p, h.symm⟩
    | inr z => exact ⟨.inr z, (show v = z.val from hi.elim id id).symm⟩
  have cross : ∀ x y, G.Adj x y →
      (∃ i j, b i = x ∧ a j = y) ∨ (∃ i j, b i = y ∧ a j = x) := by
    intro x y h
    have go : ∀ u v, u ∉ R → v ∉ L → ∃ i j, b i = u ∧ a j = v := by
      intro u v hu hv
      obtain ⟨i, hi⟩ := hb u hu
      obtain ⟨j, hj⟩ := ha v hv
      exact ⟨i, j, hi, hj⟩
    by_cases hx : x ∈ R
    · exact Or.inr (go y x (fun hy => hindR x hx y hy h)
        (fun hlx => Finset.disjoint_left.mp hdisj hlx hx))
    by_cases hy : y ∈ L
    · exact Or.inr (go y x (Finset.disjoint_left.mp hdisj hy)
        (fun hlx => hindL x hlx y hy h))
    exact Or.inl (go x y hx hy)
  have hp := matching_bound h1 h2 G a b hblocks hpart cross
  omega

end
/- ## Combining the path and forest inequalities -/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/182903 (via LTS Wiki)
private lemma two_parts {V : Type} [Fintype V] [DecidableEq V]
    (h1 : H1) (h2 : H2) (G : SimpleGraph V) (hconn : G.Connected)
    (hn : 1 < Fintype.card V) (L R : Finset V)
    (hdisjLR : Disjoint L R)
    (hindL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hindR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) :
    G.pathCoverNumber + (L.card + R.card) + 1 ≤ 2 * G.largestInducedForestSize := by
  classical
  let RG : {x : V // x ∈ L} → {y : V // y ∈ R} → Prop := fun x y => G.Adj x.1 y.1
  obtain ⟨M, A, B, hMadj, hMinj, hcov, hcardM⟩ := konig_bipartite RG
  let ν : ℕ := M.card
  let AV : Finset V := A.image Subtype.val
  let BV : Finset V := B.image Subtype.val
  have hAVsub : AV ⊆ L := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
  have hBVsub : BV ⊆ R := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
  let I : Finset V := (L \ AV) ∪ (R \ BV)
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huL | huR <;>
    rcases Finset.mem_union.mp hv with hvL | hvR
    · exact hindL u (Finset.mem_sdiff.mp huL).1 v (Finset.mem_sdiff.mp hvL).1 hadj
    · rcases hcov ⟨u, (Finset.mem_sdiff.mp huL).1⟩ ⟨v, (Finset.mem_sdiff.mp hvR).1⟩ hadj with h | h
      · exact (Finset.mem_sdiff.mp huL).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
      · exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    · rcases hcov ⟨v, (Finset.mem_sdiff.mp hvL).1⟩ ⟨u, (Finset.mem_sdiff.mp huR).1⟩ hadj.symm with h | h
      · exact (Finset.mem_sdiff.mp hvL).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
      · exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    · exact hindR u (Finset.mem_sdiff.mp huR).1 v (Finset.mem_sdiff.mp hvR).1 hadj
  have hI_card : I.card = L.card + R.card - ν := by
    have hdisjI : Disjoint (L \ AV) (R \ BV) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisjLR
    rw [Finset.card_union_of_disjoint hdisjI,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hAVsub,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hBVsub,
      Finset.card_image_of_injective A Subtype.val_injective,
      Finset.card_image_of_injective B Subtype.val_injective]
    have hAL : A.card ≤ L.card := by
      have := Finset.card_le_card hAVsub
      rwa [Finset.card_image_of_injective A Subtype.val_injective] at this
    have hBR : B.card ≤ R.card := by
      have := Finset.card_le_card hBVsub
      rwa [Finset.card_image_of_injective B Subtype.val_injective] at this
    omega
  have hp := matching_on_independent_sets h1 h2 G L R hdisjLR hindL hindR M hMadj hMinj
  have hi := indep_add_one_le_forest G hconn hn I hI_ind
  dsimp only [ν] at hI_card
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/16673 (via LTS Wiki)
private lemma arbitrary_graph {W : Type} [Fintype W] [DecidableEq W]
    (h1 : H1) (h2 : H2) (H : SimpleGraph W) (hconn : H.Connected) (hn : 1 < Fintype.card W) :
    H.pathCoverNumber + H.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * H.largestInducedForestSize := by
  classical
  have hne : ({ n | ∃ s : Finset W, (H.induce (s : Set W)).IsBipartite ∧ s.card = n }).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  have hbdd : BddAbove { n | ∃ s : Finset W, (H.induce (s : Set W)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card W, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  obtain ⟨B, hBbip, hBcard⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨c, hc⟩ := (SimpleGraph.induce_isBipartite_iff_exists_coloring H B).mp hBbip
  let X : Finset W := B.filter (fun v => c v = 0)
  let Y : Finset W := B.filter (fun v => c v = 1)
  have hXind : ∀ x ∈ X, ∀ y ∈ X, ¬ H.Adj x y := by
    intro x hx y hy hadj
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact hc x hx'.1 y hy'.1 hadj (hx'.2.trans hy'.2.symm)
  have hYind : ∀ x ∈ Y, ∀ y ∈ Y, ¬ H.Adj x y := by
    intro x hx y hy hadj
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact hc x hx'.1 y hy'.1 hadj (hx'.2.trans hy'.2.symm)
  have hXYdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    have : (0 : Fin 2) = 1 := h0.symm.trans h1
    omega
  have hXYunion : X ∪ Y = B := by
    ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have h01 : c v = 0 ∨ c v = 1 := by
        rcases c v with ⟨k, hk⟩
        have hkz : k = 0 ∨ k = 1 := by omega
        rcases hkz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 with h0 | h1
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h1⟩
  have hcard : X.card + Y.card = B.card := by
    rw [← Finset.card_union_of_disjoint hXYdisj, hXYunion]
  change B.card = H.largestInducedBipartiteSubgraphSize at hBcard
  rw [← hBcard, ← hcard]
  exact two_parts h1 h2 H hconn hn X Y hXYdisj hXind hYind

theorem main : H1 → H2 → type_of% @WrittenOnTheWallII.GraphConjecture40.conjecture40 := by
  intro h1 h2 α _ _ _ G hconn hn
  rw [conjecture40_iff_nat]
  let e := Fintype.equivFin α
  let K := G.map e.toEmbedding
  have eK : G ≃g K := SimpleGraph.Iso.map e G
  obtain ⟨hp, hb, hf⟩ := iso_invariance eK
  rw [hp, hb, hf]
  apply arbitrary_graph h1 h2 K (eK.connected_iff.mp hconn)
  simpa only [Fintype.card_fin] using hn

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3
