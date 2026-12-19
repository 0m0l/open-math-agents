import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

-- Reduction WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H1.R1 of step WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H1
-- Credit: @babababalllla

/-!
# Irreducible Split-Bipartite Digraph Reduction of Bipartite Conjecture 40 (`R2.H1`)

Reduces the 2-connected bipartite branch `WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H1`
to two clean digraph hypotheses `H1` and `H2` on the split-bipartite graph `G(D)` over `V ⊕ V`
(whose edges are `(inl u, inr v)` for `u = v ∨ adj u v`):

1. **Konig + Leaf-Augmentation Reduction**:
   Given a connected bipartite graph `G` on `V` with a maximum matching `M` of size `ν` and a
   minimum vertex cover of size `ν` (proved from Mathlib Hall marriage theorem), attaching a
   private leaf to each of the `u = |V| - 2ν` unmatched vertices produces a digraph `D'` on
   `m = ν + u` vertices whose split-bipartite graph `G(D')` satisfies:
   - `f(G(D')) ≤ f(G) + u`,
   - `p(G) ≤ p_dir(D')`,
   - `|V| + 1 ≤ ν + f(G)` (from a maximum independent set plus one vertex).
   Hence the digraph bound `m + p_dir(D') ≤ f(G(D'))` implies `p(G) + |V| + 1 ≤ 2 * f(G)`.

2. **Inductive Irreducibility Reductions on `D`** (strong induction on `|V(D)|`):
   - `r ≤ 1`: star forest `inl v0 ∪ inr univ` of size `m + 1`.
   - Vertex-deletion minimality: if `p_dir(D - u) ≥ r + 1`, any forest of `G(D - u)` of size
     `(m - 1) + (r + 1) = m + r` embeds directly into `G(D)`.
   - Degree-1 splice-contraction: if `d^+(u) = 1` (unique out-arc `u → v`) or `d^-(v) = 1`
     (by arc-reversal duality), splice-contracting `u → v` yields `D'` on `m - 1` vertices with
     `p_dir(D') ≥ r`, and any forest of `G(D')` lifts to `G(D)` plus a degree `≤ 1` vertex.
   - DAG elimination: via Konig theorem on the bipartite arc graph, `r ≤ m - |M|` and the
     complement of the minimum vertex cover induces a matching of size `2m - |M| ≥ m + r`.
   - Isolated vertex elimination: `d^+(u) = d^-(u) = 0` adds an isolated `K_2` to `G(D - u)`.
   - For `r = 2`: non-strongly-connected cuts give a 2-star forest of size `m + 2` (forcing
     strong connectedness and `δ^+, δ^- ≥ 2`), and any pair with `|N^+[a] ∩ N^+[b]| ≤ 1` or
     `|N^-[a] ∩ N^-[b]| ≤ 1` gives a 2-star forest of size `m + 2`.

This splits `R2.H1` cleanly into:
- `H1`: irreducible `r = 2` strongly connected digraphs with `δ^+, δ^- ≥ 2`, deletion-minimality,
  and two-sided pair common closed-neighborhood size `≥ 2` (`PAIR-dir` relaxation);
- `H2`: irreducible `r ≥ 3` non-acyclic digraphs with no degree-1 vertices, no isolated vertices,
  and deletion-minimality.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H1_R1

open SimpleGraph

/-- Irreducible `r = 2` split-bipartite digraph forest bound (`PAIR-dir` relaxation):
for every strongly connected irreflexive digraph on `m ≥ 3` vertices with directed path cover
number `2`, minimum out-degree and in-degree at least `2`, no vertex deletion increasing the
directed path cover number above `2`, and every pair of distinct vertices sharing at least two
common closed out-neighbors and at least two common closed in-neighbors, the split-bipartite
graph on `V ⊕ V` has an induced forest of size at least `m + 2`. -/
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
    Fintype.card V + 2 ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

/-- Irreducible `r ≥ 3` split-bipartite digraph forest bound:
for every non-acyclic irreflexive digraph on `m` vertices with directed path cover number `r ≥ 3`,
no vertex of out-degree `1` or in-degree `1`, no isolated vertex, and no vertex deletion
increasing the directed path cover number above `r`, the split-bipartite graph on `V ⊕ V`
has an induced forest of size at least `m + r`. -/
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
    Fintype.card V + r ≤
      (SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize

section

/- ### Section 1: Basic Acyclicity and Forest-Size Lemmas -/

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
    push_neg at hlt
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
    intro V _ _ adj _ hm hirr r hcov hmin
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
                        push_neg at hall
                        exact hmin 1 (by omega) ⟨fun _ => P, fun _ => ⟨hnd, hch⟩,
                          fun v => ⟨0, hall v, fun j _ => Subsingleton.elim j 0⟩⟩
                      rw [← hm]
                      exact h1 V adj hirr hm3 hnt hcov hout2 hin2 hsc hdel hpairOut hpairIn
                    · push_neg at hpairIn
                      obtain ⟨a, b, hab, hlt⟩ := hpairIn
                      have hfl := splitBip_forest_flip adj
                      rw [← hm, ← hfl]
                      exact splitBip_twostar_out_bound (fun u v => adj v u) a b hab (by omega)
                  · push_neg at hpairOut
                    obtain ⟨a, b, hab, hlt⟩ := hpairOut
                    rw [← hm]
                    exact splitBip_twostar_out_bound adj a b hab (by omega)
                · push_neg at hsc
                  obtain ⟨U, hUne, hUneU, hcut⟩ := hsc
                  rw [← hm]
                  exact splitBip_non_sc_bound adj U hUne hUneU hcut
              · have hr3 : 3 ≤ r := by omega
                rw [← hm]
                exact h2 V adj r hr3 hirr hcov hmin hout1 hin1 hiso hcyc hdel
            · -- Isolated vertex u
              push_neg at hiso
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
                push_neg at hlt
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
            push_neg at hcyc
            rw [← hm]
            exact splitBip_dag_bound adj r hmin hcyc
        · -- In-degree 1 splice-contraction via duality
          push_neg at hin1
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
            push_neg at hlt
            have hT := splice_out_dirPathCover_lift adjT v u huv_ne huv r' hcov'
            exact hmin r' hlt ((dirPathCover_flip_iff adj r').mp hT)
          have hih := ih (m - 1) (by omega) V' adj' hcardV' (fun x h => h.1 rfl) r' hcov' hmin'
          have hlift := splice_out_forest_lift adjT v u huv_ne huniq_in
          dsimp only [V', adj', adjT] at hih hlift
          rw [splitBip_forest_flip adj] at hlift
          omega
      · -- Out-degree 1 splice-contraction
        push_neg at hout1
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
          push_neg at hlt
          exact hmin r' hlt (splice_out_dirPathCover_lift adj u v hvu_ne huv r' hcov')
        have hih := ih (m - 1) (by omega) V' adj' hcardV' (fun x h => h.1 rfl) r' hcov' hmin'
        have hlift := splice_out_forest_lift adj u v hvu_ne huniq_out
        dsimp only [V', adj'] at hih hlift
        omega
    · -- Vertex-deletion reduction: ∃ u with p_dir(D - u) ≥ r + 1
      push_neg at hdel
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
        push_neg at hlt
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

private lemma expand_leaf_path_nodup {V : Type*} [DecidableEq V]
    {L R : Finset V} (hdisjLR : Disjoint L R)
    {M : Finset ({x : V // x ∈ L} × {y : V // y ∈ R})}
    (hMinj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    let W := {p : {x : V // x ∈ L} × {y : V // y ∈ R} // p ∈ M} ⊕
      ({x : {x : V // x ∈ L} // x ∉ M.image Prod.fst} ⊕
       {y : {y : V // y ∈ R} // y ∉ M.image Prod.snd})
    let expand : W → List V := fun w =>
      match w with
      | Sum.inl p => [p.1.2.1, p.1.1.1]
      | Sum.inr (Sum.inl x) => [x.1.1]
      | Sum.inr (Sum.inr y) => [y.1.1]
    ∀ (l : List W), l.Nodup → (l.flatMap expand).Nodup := by
  intro W expand l
  have hdisj_exp : ∀ w₁ w₂ : W, w₁ ≠ w₂ → ∀ v ∈ expand w₁, v ∉ expand w₂ := by
    intro w₁ w₂ hne v hv1 hv2
    have hLR : ∀ (a : {x : V // x ∈ L}) (b : {y : V // y ∈ R}), a.1 ≠ b.1 :=
      fun a b h => Finset.disjoint_left.mp hdisjLR a.2 (h ▸ b.2)
    cases w₁ with
    | inl p1 =>
      cases w₂ with
      | inl p2 =>
        have hpne : p1.1 ≠ p2.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
        have h12 := hMinj p1.1 p1.2 p2.1 p2.2 hpne
        simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
        · exact h12.2 (Subtype.ext h)
        · exact hLR p2.1.1 p1.1.2 h.symm
        · exact hLR p1.1.1 p2.1.2 h
        · exact h12.1 (Subtype.ext h)
      | inr w2 =>
        cases w2 with
        | inl x2 =>
          simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
          subst hv2
          rcases hv1 with h | h
          · exact hLR x2.1 p1.1.2 h
          · exact x2.2 (Finset.mem_image.mpr ⟨p1.1, p1.2, Subtype.ext h.symm⟩)
        | inr y2 =>
          simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
          subst hv2
          rcases hv1 with h | h
          · exact y2.2 (Finset.mem_image.mpr ⟨p1.1, p1.2, Subtype.ext h.symm⟩)
          · exact hLR p1.1.1 y2.1 h.symm
    | inr w1 =>
      cases w1 with
      | inl x1 =>
        simp only [expand, List.mem_singleton] at hv1
        subst hv1
        cases w₂ with
        | inl p2 =>
          simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with h | h
          · exact hLR x1.1 p2.1.2 h
          · exact x1.2 (Finset.mem_image.mpr ⟨p2.1, p2.2, Subtype.ext h.symm⟩)
        | inr w2 =>
          cases w2 with
          | inl x2 =>
            simp only [expand, List.mem_singleton] at hv2
            exact hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Subtype.ext hv2)))
          | inr y2 =>
            simp only [expand, List.mem_singleton] at hv2
            exact hLR x1.1 y2.1 hv2
      | inr y1 =>
        simp only [expand, List.mem_singleton] at hv1
        subst hv1
        cases w₂ with
        | inl p2 =>
          simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with h | h
          · exact y1.2 (Finset.mem_image.mpr ⟨p2.1, p2.2, Subtype.ext h.symm⟩)
          · exact hLR p2.1.1 y1.1 h.symm
        | inr w2 =>
          cases w2 with
          | inl x2 =>
            simp only [expand, List.mem_singleton] at hv2
            exact hLR x2.1 y1.1 hv2.symm
          | inr y2 =>
            simp only [expand, List.mem_singleton] at hv2
            exact hne (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext hv2)))
  have hnd_each : ∀ w : W, (expand w).Nodup := by
    intro w
    cases w with
    | inl p =>
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      intro h
      exact Finset.disjoint_left.mp hdisjLR p.1.1.2 (h.symm ▸ p.1.2.2)
    | inr w' => cases w' <;> simp [expand]
  induction l with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd_each w, ih hnd.2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_flatMap.mp hy with ⟨w', hw', hxw'⟩
    have hne : w ≠ w' := fun h => hnd.1 (h ▸ hw')
    exact hdisj_exp w w' hne x hx hxw'

private lemma expand_leaf_path_isChain {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {L R : Finset V}
    {M : Finset ({x : V // x ∈ L} × {y : V // y ∈ R})}
    (hMadj : ∀ p ∈ M, G.Adj p.1.1 p.2.1) :
    let W := {p : {x : V // x ∈ L} × {y : V // y ∈ R} // p ∈ M} ⊕
      ({x : {x : V // x ∈ L} // x ∉ M.image Prod.fst} ⊕
       {y : {y : V // y ∈ R} // y ∉ M.image Prod.snd})
    let adjW : W → W → Prop := fun w₁ w₂ =>
      w₁ ≠ w₂ ∧
      match w₁, w₂ with
      | Sum.inl p1, Sum.inl p2 => G.Adj p1.1.1.1 p2.1.2.1
      | Sum.inl p1, Sum.inr (Sum.inr y2) => G.Adj p1.1.1.1 y2.1.1
      | Sum.inr (Sum.inl x1), Sum.inl p2 => G.Adj x1.1.1 p2.1.2.1
      | Sum.inr (Sum.inl x1), Sum.inr (Sum.inr y2) => G.Adj x1.1.1 y2.1.1
      | _, _ => False
    let expand : W → List V := fun w =>
      match w with
      | Sum.inl p => [p.1.2.1, p.1.1.1]
      | Sum.inr (Sum.inl x) => [x.1.1]
      | Sum.inr (Sum.inr y) => [y.1.1]
    ∀ (l : List W), l.IsChain adjW → (l.flatMap expand).IsChain G.Adj := by
  intro W adjW expand l
  have hch_each : ∀ w : W, (expand w).IsChain G.Adj := by
    intro w
    cases w with
    | inl p =>
      simp only [expand, List.isChain_pair]
      exact (hMadj p.1 p.2).symm
    | inr w' => cases w' <;> simp [expand]
  induction l with
  | nil => intro _; simp
  | cons w ws ih =>
    intro hch
    cases ws with
    | nil =>
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hch_each w
    | cons w₂ rest =>
      rw [List.isChain_cons_cons] at hch
      have htail := ih hch.2
      rw [List.flatMap_cons]
      have hrest : (w₂ :: rest).flatMap expand = expand w₂ ++ rest.flatMap expand := List.flatMap_cons
      rw [hrest] at htail ⊢
      rw [List.isChain_append]
      refine ⟨hch_each w, htail, ?_⟩
      intro a ha b hb
      have hstep := hch.1.2
      have hhead : (expand w₂ ++ rest.flatMap expand).head? = (expand w₂).head? := by
        cases w₂ with
        | inl _ => rfl
        | inr z => cases z <;> rfl
      rw [hhead] at hb
      cases w with
      | inl p1 =>
        cases w₂ with
        | inl p2 =>
          simp only [expand, List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
            Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb
          exact hstep
        | inr z2 =>
          cases z2 with
          | inl _ => exact False.elim hstep
          | inr y2 =>
            simp only [expand, List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
              Option.mem_def, Option.some.injEq] at ha hb
            subst ha; subst hb
            exact hstep
      | inr z1 =>
        cases z1 with
        | inl x1 =>
          cases w₂ with
          | inl p2 =>
            simp only [expand, List.getLast?_singleton, List.head?_cons,
              Option.mem_def, Option.some.injEq] at ha hb
            subst ha; subst hb
            exact hstep
          | inr z2 =>
            cases z2 with
            | inl _ => exact False.elim hstep
            | inr y2 =>
              simp only [expand, List.getLast?_singleton, List.head?_cons,
                Option.mem_def, Option.some.injEq] at ha hb
              subst ha; subst hb
              exact hstep
        | inr _ =>
          cases w₂ with
          | inl _ => exact False.elim hstep
          | inr z2 => cases z2 <;> exact False.elim hstep

end

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2.H1 := by
  intro h1 h2 V _ _ G hcard4 hconn _ hbip _ _ _ _ _ _
  classical
  -- Step 1: Extract bipartition (L, R) from G.IsBipartite
  obtain ⟨c⟩ := hbip
  let L : Finset V := Finset.univ.filter (fun v => c v = 0)
  let R : Finset V := Finset.univ.filter (fun v => c v = 1)
  have hdisjLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    have h0 : c v = 0 := (Finset.mem_filter.mp hvL).2
    have h1' : c v = 1 := (Finset.mem_filter.mp hvR).2
    rw [h0] at h1'
    exact absurd h1' (by decide)
  have hunionLR : L ∪ R = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, L, R]
    have hlt := (c v).2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1'
    · left; exact Fin.ext (by omega)
    · right; exact Fin.ext h1'
  have hcardLR : L.card + R.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisjLR, hunionLR, Finset.card_univ]
  have hindL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hindR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v := by
    intro u hu v hv hadj
    exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  -- Step 2: Apply Konig theorem to the bipartite adjacency relation on L x R
  let RG : {x : V // x ∈ L} → {y : V // y ∈ R} → Prop := fun x y => G.Adj x.1 y.1
  obtain ⟨M, A, B, hMadj, hMinj, hcov, hcardM⟩ := konig_bipartite RG
  let ν : ℕ := M.card
  -- Show ν ≥ 1 since G is connected on ≥ 4 vertices
  have hν_pos : 1 ≤ ν := by
    by_contra h0
    have hM0 : M.card = 0 := by omega
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hnoedge : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      have hu : u ∈ L ∨ u ∈ R := Finset.mem_union.mp (by rw [hunionLR]; exact Finset.mem_univ u)
      have hv : v ∈ L ∨ v ∈ R := Finset.mem_union.mp (by rw [hunionLR]; exact Finset.mem_univ v)
      rcases hu with huL | huR <;> rcases hv with hvL | hvR
      · exact hindL u huL v hvL huv
      · rcases hcov ⟨u, huL⟩ ⟨v, hvR⟩ huv with h | h <;> simp [hA0, hB0] at h
      · rcases hcov ⟨v, hvL⟩ ⟨u, huR⟩ huv.symm with h | h <;> simp [hA0, hB0] at h
      · exact hindR u huR v hvR huv
    have h1lt : 1 < Fintype.card V := by omega
    obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1lt
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact huv rfl
    | cons hadj _ => exact hnoedge _ _ hadj
  -- Step 3: Independent set + 1 vertex gives |V| + 1 ≤ ν + f(G)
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
  have hI_card : I.card = Fintype.card V - ν := by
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
  have hI_lt : I.card < Fintype.card V := by omega
  have hex_v0 : ∃ v₀ : V, v₀ ∉ I := by
    by_contra hall
    push_neg at hall
    have hEq : I = Finset.univ := Finset.eq_univ_of_forall hall
    rw [hEq, Finset.card_univ] at hI_lt
    exact lt_irrefl _ hI_lt
  obtain ⟨v₀, hv0⟩ := hex_v0
  have hf_alpha : Fintype.card V + 1 ≤ ν + G.largestInducedForestSize := by
    have hle := card_le_largestInducedForestSize G (insert v₀ I) (isAcyclic_induce_star_add G I v₀ hI_ind)
    rw [Finset.card_insert_of_notMem hv0, hI_card] at hle
    have hνle : ν ≤ Fintype.card V := by
      have hAL : A.card ≤ L.card := by
        have := Finset.card_le_card hAVsub
        rwa [Finset.card_image_of_injective A Subtype.val_injective] at this
      have hBR : B.card ≤ R.card := by
        have := Finset.card_le_card hBVsub
        rwa [Finset.card_image_of_injective B Subtype.val_injective] at this
      omega
    omega
  -- Step 4: Construct leaf-augmented digraph W and adjW
  let W : Type := {p : {x : V // x ∈ L} × {y : V // y ∈ R} // p ∈ M} ⊕
    ({x : {x : V // x ∈ L} // x ∉ M.image Prod.fst} ⊕
     {y : {y : V // y ∈ R} // y ∉ M.image Prod.snd})
  let adjW : W → W → Prop := fun w₁ w₂ =>
    w₁ ≠ w₂ ∧
    match w₁, w₂ with
    | Sum.inl p1, Sum.inl p2 => G.Adj p1.1.1.1 p2.1.2.1
    | Sum.inl p1, Sum.inr (Sum.inr y2) => G.Adj p1.1.1.1 y2.1.1
    | Sum.inr (Sum.inl x1), Sum.inl p2 => G.Adj x1.1.1 p2.1.2.1
    | Sum.inr (Sum.inl x1), Sum.inr (Sum.inr y2) => G.Adj x1.1.1 y2.1.1
    | _, _ => False
  have hMfst_card : (M.image Prod.fst).card = ν := by
    rw [Finset.card_image_iff]
    intro p hp q hq heq
    by_contra hne
    exact (hMinj p hp q hq hne).1 heq
  have hMsnd_card : (M.image Prod.snd).card = ν := by
    rw [Finset.card_image_iff]
    intro p hp q hq heq
    by_contra hne
    exact (hMinj p hp q hq hne).2 heq
  have hνL : ν ≤ L.card := by
    rw [← hMfst_card]
    have := (M.image Prod.fst).card_le_univ
    simpa [Fintype.card_coe] using this
  have hνR : ν ≤ R.card := by
    rw [← hMsnd_card]
    have := (M.image Prod.snd).card_le_univ
    simpa [Fintype.card_coe] using this
  let uL : ℕ := L.card - ν
  let uR : ℕ := R.card - ν
  have hcard_uL : Fintype.card {x : {x : V // x ∈ L} // x ∉ M.image Prod.fst} = uL := by
    have := Fintype.card_subtype_compl (fun x : {x : V // x ∈ L} => x ∈ M.image Prod.fst)
    simp only [Fintype.card_coe, hMfst_card] at this
    exact this
  have hcard_uR : Fintype.card {y : {y : V // y ∈ R} // y ∉ M.image Prod.snd} = uR := by
    have := Fintype.card_subtype_compl (fun y : {y : V // y ∈ R} => y ∈ M.image Prod.snd)
    simp only [Fintype.card_coe, hMsnd_card] at this
    exact this
  have hcardW : Fintype.card W = ν + uL + uR := by
    simp only [W, Fintype.card_sum, Fintype.card_coe, hcard_uL, hcard_uR]
    omega
  -- Step 5: Apply digraph_forest_bound to (W, adjW)
  obtain ⟨r, _, hcovW, hminW⟩ := exists_min_dirPathCover adjW
  have hdiag_bound := digraph_forest_bound h1 h2 (Fintype.card W) W adjW rfl (fun w h => h.1 rfl) r hcovW hminW
  -- Step 6: Show f(splitBip adjW) ≤ f(G) + (uL + uR)
  let GW := SimpleGraph.fromRel (fun x y : W ⊕ W =>
    ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adjW u v))
  let dummy : Finset (W ⊕ W) :=
    (Finset.univ.image (fun x : {x : {x : V // x ∈ L} // x ∉ M.image Prod.fst} =>
      Sum.inr (Sum.inr (Sum.inl x)))) ∪
    (Finset.univ.image (fun y : {y : {y : V // y ∈ R} // y ∉ M.image Prod.snd} =>
      Sum.inl (Sum.inr (Sum.inr y))))
  have hdummy_card : dummy.card = uL + uR := by
    have hdisjD : Disjoint
        (Finset.univ.image (fun x : {x : {x : V // x ∈ L} // x ∉ M.image Prod.fst} =>
          Sum.inr (Sum.inr (Sum.inl x)) : _ → W ⊕ W))
        (Finset.univ.image (fun y : {y : {y : V // y ∈ R} // y ∉ M.image Prod.snd} =>
          Sum.inl (Sum.inr (Sum.inr y)) : _ → W ⊕ W)) := by
      rw [Finset.disjoint_left]
      intro z h1' h2'
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩
      cases h
    rw [Finset.card_union_of_disjoint hdisjD,
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))),
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))),
      Finset.card_univ, Finset.card_univ, hcard_uL, hcard_uR]
  let toV : W ⊕ W → Option V := fun z =>
    match z with
    | Sum.inl (Sum.inl p) => some p.1.1.1
    | Sum.inl (Sum.inr (Sum.inl x)) => some x.1.1
    | Sum.inl (Sum.inr (Sum.inr _)) => none
    | Sum.inr (Sum.inl p) => some p.1.2.1
    | Sum.inr (Sum.inr (Sum.inl _)) => none
    | Sum.inr (Sum.inr (Sum.inr y)) => some y.1.1
  have htoV_none : ∀ z : W ⊕ W, toV z = none ↔ z ∈ dummy := by
    intro z
    cases z with
    | inl w =>
      cases w with
      | inl p => simp [toV, dummy]
      | inr w' =>
        cases w' with
        | inl x =>
          simp only [toV, dummy, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            reduceCtorEq, false_iff]
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
        | inr y => simp [toV, dummy]
    | inr w =>
      cases w with
      | inl p => simp [toV, dummy]
      | inr w' =>
        cases w' with
        | inl x => simp [toV, dummy]
        | inr y =>
          simp only [toV, dummy, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            reduceCtorEq, false_iff]
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  have htoV_inj : ∀ z₁ z₂ : W ⊕ W, ∀ v : V, toV z₁ = some v → toV z₂ = some v → z₁ = z₂ := by
    have hLR : ∀ (a : {x : V // x ∈ L}) (b : {y : V // y ∈ R}), a.1 ≠ b.1 :=
      fun a b h => Finset.disjoint_left.mp hdisjLR a.2 (h ▸ b.2)
    intro z₁ z₂ v h1' h2'
    cases z₁ with
    | inl w1 =>
      cases w1 with
      | inl p1 =>
        simp only [toV, Option.some.injEq] at h1'; subst h1'
        cases z₂ with
        | inl w2 =>
          cases w2 with
          | inl p2 =>
            simp only [toV, Option.some.injEq] at h2'
            by_contra hne
            exact (hMinj p1.1 p1.2 p2.1 p2.2 (fun h => hne (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext h))))).1 (Subtype.ext h2'.symm)
          | inr w2' =>
            cases w2' with
            | inl x2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (x2.2 (Finset.mem_image.mpr ⟨p1.1, p1.2, Subtype.ext h2'.symm⟩))
            | inr _ => simp [toV] at h2'
        | inr w2 =>
          cases w2 with
          | inl p2 =>
            simp only [toV, Option.some.injEq] at h2'
            exact False.elim (hLR p1.1.1 p2.1.2 h2'.symm)
          | inr w2' =>
            cases w2' with
            | inl _ => simp [toV] at h2'
            | inr y2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (hLR p1.1.1 y2.1 h2'.symm)
      | inr w1' =>
        cases w1' with
        | inl x1 =>
          simp only [toV, Option.some.injEq] at h1'; subst h1'
          cases z₂ with
          | inl w2 =>
            cases w2 with
            | inl p2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (x1.2 (Finset.mem_image.mpr ⟨p2.1, p2.2, Subtype.ext h2'⟩))
            | inr w2' =>
              cases w2' with
              | inl x2 =>
                simp only [toV, Option.some.injEq] at h2'
                exact congrArg (Sum.inl ∘ Sum.inr ∘ Sum.inl) (Subtype.ext (Subtype.ext h2'.symm))
              | inr _ => simp [toV] at h2'
          | inr w2 =>
            cases w2 with
            | inl p2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (hLR x1.1 p2.1.2 h2'.symm)
            | inr w2' =>
              cases w2' with
              | inl _ => simp [toV] at h2'
              | inr y2 =>
                simp only [toV, Option.some.injEq] at h2'
                exact False.elim (hLR x1.1 y2.1 h2'.symm)
        | inr _ => simp [toV] at h1'
    | inr w1 =>
      cases w1 with
      | inl p1 =>
        simp only [toV, Option.some.injEq] at h1'; subst h1'
        cases z₂ with
        | inl w2 =>
          cases w2 with
          | inl p2 =>
            simp only [toV, Option.some.injEq] at h2'
            exact False.elim (hLR p2.1.1 p1.1.2 h2')
          | inr w2' =>
            cases w2' with
            | inl x2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (hLR x2.1 p1.1.2 h2')
            | inr _ => simp [toV] at h2'
        | inr w2 =>
          cases w2 with
          | inl p2 =>
            simp only [toV, Option.some.injEq] at h2'
            by_contra hne
            exact (hMinj p1.1 p1.2 p2.1 p2.2 (fun h => hne (congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))))).2 (Subtype.ext h2'.symm)
          | inr w2' =>
            cases w2' with
            | inl _ => simp [toV] at h2'
            | inr y2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (y2.2 (Finset.mem_image.mpr ⟨p1.1, p1.2, Subtype.ext h2'.symm⟩))
      | inr w1' =>
        cases w1' with
        | inl _ => simp [toV] at h1'
        | inr y1 =>
          simp only [toV, Option.some.injEq] at h1'; subst h1'
          cases z₂ with
          | inl w2 =>
            cases w2 with
            | inl p2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (hLR p2.1.1 y1.1 h2')
            | inr w2' =>
              cases w2' with
              | inl x2 =>
                simp only [toV, Option.some.injEq] at h2'
                exact False.elim (hLR x2.1 y1.1 h2')
              | inr _ => simp [toV] at h2'
          | inr w2 =>
            cases w2 with
            | inl p2 =>
              simp only [toV, Option.some.injEq] at h2'
              exact False.elim (y1.2 (Finset.mem_image.mpr ⟨p2.1, p2.2, Subtype.ext h2'⟩))
            | inr w2' =>
              cases w2' with
              | inl _ => simp [toV] at h2'
              | inr y2 =>
                simp only [toV, Option.some.injEq] at h2'
                exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext h2'.symm))
  have hGW_adj_of_G : ∀ z₁ z₂ : W ⊕ W, ∀ v₁ v₂ : V,
      toV z₁ = some v₁ → toV z₂ = some v₂ → G.Adj v₁ v₂ → GW.Adj z₁ z₂ := by
    intro z₁ z₂ v₁ v₂ h1' h2' hadj
    dsimp only [GW]
    rw [splitBip_adj_iff]
    cases z₁ with
    | inl w1 =>
      cases z₂ with
      | inl w2 =>
        -- Both in L, impossible since L is independent
        have hv1L : v₁ ∈ L := by
          cases w1 with
          | inl p1 => simp only [toV, Option.some.injEq] at h1'; exact h1' ▸ p1.1.1.2
          | inr w1' =>
            cases w1' with
            | inl x1 => simp only [toV, Option.some.injEq] at h1'; exact h1' ▸ x1.1.2
            | inr _ => simp [toV] at h1'
        have hv2L : v₂ ∈ L := by
          cases w2 with
          | inl p2 => simp only [toV, Option.some.injEq] at h2'; exact h2' ▸ p2.1.1.2
          | inr w2' =>
            cases w2' with
            | inl x2 => simp only [toV, Option.some.injEq] at h2'; exact h2' ▸ x2.1.2
            | inr _ => simp [toV] at h2'
        exact False.elim (hindL v₁ hv1L v₂ hv2L hadj)
      | inr w2 =>
        refine Or.inl ⟨w1, w2, rfl, rfl, ?_⟩
        by_cases heq : w1 = w2
        · exact Or.inl heq
        · refine Or.inr ⟨heq, ?_⟩
          cases w1 with
          | inl p1 =>
            simp only [toV, Option.some.injEq] at h1'; subst h1'
            cases w2 with
            | inl p2 => simp only [toV, Option.some.injEq] at h2'; subst h2'; exact hadj
            | inr w2' =>
              cases w2' with
              | inl _ => simp [toV] at h2'
              | inr y2 => simp only [toV, Option.some.injEq] at h2'; subst h2'; exact hadj
          | inr w1' =>
            cases w1' with
            | inl x1 =>
              simp only [toV, Option.some.injEq] at h1'; subst h1'
              cases w2 with
              | inl p2 => simp only [toV, Option.some.injEq] at h2'; subst h2'; exact hadj
              | inr w2' =>
                cases w2' with
                | inl _ => simp [toV] at h2'
                | inr y2 => simp only [toV, Option.some.injEq] at h2'; subst h2'; exact hadj
            | inr _ => simp [toV] at h1'
    | inr w1 =>
      cases z₂ with
      | inl w2 =>
        refine Or.inr ⟨w2, w1, rfl, rfl, ?_⟩
        by_cases heq : w2 = w1
        · exact Or.inl heq
        · refine Or.inr ⟨heq, ?_⟩
          cases w2 with
          | inl p2 =>
            simp only [toV, Option.some.injEq] at h2'; subst h2'
            cases w1 with
            | inl p1 => simp only [toV, Option.some.injEq] at h1'; subst h1'; exact hadj.symm
            | inr w1' =>
              cases w1' with
              | inl _ => simp [toV] at h1'
              | inr y1 => simp only [toV, Option.some.injEq] at h1'; subst h1'; exact hadj.symm
          | inr w2' =>
            cases w2' with
            | inl x2 =>
              simp only [toV, Option.some.injEq] at h2'; subst h2'
              cases w1 with
              | inl p1 => simp only [toV, Option.some.injEq] at h1'; subst h1'; exact hadj.symm
              | inr w1' =>
                cases w1' with
                | inl _ => simp [toV] at h1'
                | inr y1 => simp only [toV, Option.some.injEq] at h1'; subst h1'; exact hadj.symm
            | inr _ => simp [toV] at h2'
      | inr w2 =>
        have hv1R : v₁ ∈ R := by
          cases w1 with
          | inl p1 => simp only [toV, Option.some.injEq] at h1'; exact h1' ▸ p1.1.2.2
          | inr w1' =>
            cases w1' with
            | inl _ => simp [toV] at h1'
            | inr y1 => simp only [toV, Option.some.injEq] at h1'; exact h1' ▸ y1.1.2
        have hv2R : v₂ ∈ R := by
          cases w2 with
          | inl p2 => simp only [toV, Option.some.injEq] at h2'; exact h2' ▸ p2.1.2.2
          | inr w2' =>
            cases w2' with
            | inl _ => simp [toV] at h2'
            | inr y2 => simp only [toV, Option.some.injEq] at h2'; exact h2' ▸ y2.1.2
        exact False.elim (hindR v₁ hv1R v₂ hv2R hadj)
  have hfW_le : GW.largestInducedForestSize ≤ G.largestInducedForestSize + (uL + uR) := by
    apply largestInducedForestSize_le_of_forall
    intro F hF
    let Freal : Finset (W ⊕ W) := F \ dummy
    let FV : Finset V := Freal.biUnion (fun z => (toV z).toFinset)
    have hFV_card : FV.card = Freal.card := by
      have hne_each : ∀ z ∈ Freal, ∃ v : V, toV z = some v := by
        intro z hz
        have hnotd : z ∉ dummy := (Finset.mem_sdiff.mp hz).2
        have hnotn : toV z ≠ none := fun h => hnotd ((htoV_none z).mp h)
        exact Option.ne_none_iff_exists'.mp hnotn
      have hFV_eq : FV = Freal.attach.image (fun z => (hne_each z.1 z.2).choose) := by
        ext v
        simp only [FV, Finset.mem_biUnion, Option.mem_toFinset, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨z, hz, hzv⟩
          refine ⟨z, hz, ?_⟩
          have hch := (hne_each z hz).choose_spec
          rw [hch] at hzv
          exact Option.some.inj hzv
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, (hne_each z hz).choose_spec⟩
      rw [hFV_eq, Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro z₁ z₂ h
        have hs1 := (hne_each z₁.1 z₁.2).choose_spec
        have hs2 := (hne_each z₂.1 z₂.2).choose_spec
        dsimp only at h
        rw [← h] at hs2
        exact Subtype.ext (htoV_inj z₁.1 z₂.1 _ hs1 hs2)
    have hFV_acyc : (G.induce (FV : Set V)).IsAcyclic := by
      have hpre : ∀ v : (FV : Set V), ∃ z : (F : Set (W ⊕ W)), toV z.1 = some v.1 := by
        intro v
        have hvFV : v.1 ∈ FV := Finset.mem_coe.mp v.2
        rcases Finset.mem_biUnion.mp hvFV with ⟨z, hz, hzv⟩
        exact ⟨⟨z, Finset.mem_coe.mpr (Finset.mem_sdiff.mp hz).1⟩, Option.mem_toFinset.mp hzv⟩
      choose g hg using hpre
      refine isAcyclic_of_embed g ?_ ?_ hF
      · intro x y hxy
        have hx := hg x
        have hy := hg y
        rw [hxy] at hx
        rw [hx] at hy
        exact Subtype.ext (Option.some.inj hy)
      · intro x y hxy
        rw [SimpleGraph.induce_adj] at hxy ⊢
        exact hGW_adj_of_G (g x).1 (g y).1 x.1 y.1 (hg x) (hg y) hxy
    have hFV_le : FV.card ≤ G.largestInducedForestSize := card_le_largestInducedForestSize G FV hFV_acyc
    have hF_le : F.card ≤ Freal.card + dummy.card := by
      have hsub : F ⊆ Freal ∪ dummy := by
        intro z hz
        by_cases hd : z ∈ dummy
        · exact Finset.mem_union_right _ hd
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hd⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  -- Step 7: Show G.pathCoverNumber ≤ r by expanding the directed r-path cover of W
  have hp_le_r : G.pathCoverNumber ≤ r := by
    rcases hcovW with ⟨P, hP, hPcov⟩
    let expand : W → List V := fun w =>
      match w with
      | Sum.inl p => [p.1.2.1, p.1.1.1]
      | Sum.inr (Sum.inl x) => [x.1.1]
      | Sum.inr (Sum.inr y) => [y.1.1]
    apply pathCoverNumber_le_of_lists G r (fun i => (P i).flatMap expand)
    · intro i
      exact ⟨expand_leaf_path_nodup hdisjLR hMinj (P i) (hP i).1,
        expand_leaf_path_isChain G hMadj (P i) (hP i).2⟩
    · intro v
      have hv_part : ∃! w : W, v ∈ expand w := by
        have hvLR : v ∈ L ∨ v ∈ R := Finset.mem_union.mp (by rw [hunionLR]; exact Finset.mem_univ v)
        have hLR : ∀ (a : {x : V // x ∈ L}) (b : {y : V // y ∈ R}), a.1 ≠ b.1 :=
          fun a b h => Finset.disjoint_left.mp hdisjLR a.2 (h ▸ b.2)
        rcases hvLR with hvL | hvR
        · by_cases hm : (⟨v, hvL⟩ : {x : V // x ∈ L}) ∈ M.image Prod.fst
          · rcases Finset.mem_image.mp hm with ⟨p, hpM, hp1⟩
            refine ⟨Sum.inl ⟨p, hpM⟩, by simp [expand, hp1], ?_⟩
            intro w hw
            cases w with
            | inl q =>
              simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h | h
              · exact False.elim (hLR ⟨v, hvL⟩ q.1.2 h)
              · by_contra hne
                exact (hMinj q.1 q.2 p hpM (fun heq => hne (congrArg Sum.inl (Subtype.ext heq)))).1
                  (hp1.symm ▸ Subtype.ext h.symm)
            | inr w' =>
              cases w' with
              | inl x =>
                simp only [expand, List.mem_singleton] at hw
                exact False.elim (x.2 (by convert hm using 1; exact Subtype.ext hw.symm))
              | inr y =>
                simp only [expand, List.mem_singleton] at hw
                exact False.elim (hLR ⟨v, hvL⟩ y.1 hw)
          · refine ⟨Sum.inr (Sum.inl ⟨⟨v, hvL⟩, hm⟩), by simp [expand], ?_⟩
            intro w hw
            cases w with
            | inl q =>
              simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h | h
              · exact False.elim (hLR ⟨v, hvL⟩ q.1.2 h)
              · exact False.elim (hm (Finset.mem_image.mpr ⟨q.1, q.2, Subtype.ext h.symm⟩))
            | inr w' =>
              cases w' with
              | inl x =>
                simp only [expand, List.mem_singleton] at hw
                exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Subtype.ext hw.symm))
              | inr y =>
                simp only [expand, List.mem_singleton] at hw
                exact False.elim (hLR ⟨v, hvL⟩ y.1 hw)
        · by_cases hm : (⟨v, hvR⟩ : {y : V // y ∈ R}) ∈ M.image Prod.snd
          · rcases Finset.mem_image.mp hm with ⟨p, hpM, hp2⟩
            refine ⟨Sum.inl ⟨p, hpM⟩, by simp [expand, hp2], ?_⟩
            intro w hw
            cases w with
            | inl q =>
              simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h | h
              · by_contra hne
                exact (hMinj q.1 q.2 p hpM (fun heq => hne (congrArg Sum.inl (Subtype.ext heq)))).2
                  (hp2.symm ▸ Subtype.ext h.symm)
              · exact False.elim (hLR q.1.1 ⟨v, hvR⟩ h.symm)
            | inr w' =>
              cases w' with
              | inl x =>
                simp only [expand, List.mem_singleton] at hw
                exact False.elim (hLR x.1 ⟨v, hvR⟩ hw.symm)
              | inr y =>
                simp only [expand, List.mem_singleton] at hw
                exact False.elim (y.2 (by convert hm using 1; exact Subtype.ext hw.symm))
          · refine ⟨Sum.inr (Sum.inr ⟨⟨v, hvR⟩, hm⟩), by simp [expand], ?_⟩
            intro w hw
            cases w with
            | inl q =>
              simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with h | h
              · exact False.elim (hm (Finset.mem_image.mpr ⟨q.1, q.2, Subtype.ext h.symm⟩))
              · exact False.elim (hLR q.1.1 ⟨v, hvR⟩ h.symm)
            | inr w' =>
              cases w' with
              | inl x =>
                simp only [expand, List.mem_singleton] at hw
                exact False.elim (hLR x.1 ⟨v, hvR⟩ hw.symm)
              | inr y =>
                simp only [expand, List.mem_singleton] at hw
                exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext hw.symm))
      obtain ⟨w, hvw, hw_uniq⟩ := hv_part
      obtain ⟨i, hiw, hi_uniq⟩ := hPcov w
      refine ⟨i, List.mem_flatMap.mpr ⟨w, hiw, hvw⟩, ?_⟩
      intro j hj
      rcases List.mem_flatMap.mp hj with ⟨w', hw'j, hvw'⟩
      have hweq : w' = w := hw_uniq w' hvw'
      exact hi_uniq j (hweq ▸ hw'j)
  -- Step 8: Combine all inequalities!
  dsimp only [GW] at hfW_le
  omega

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H1_R1
