import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @sovrana

/-!
# Alon-Tarsi, snark cores without heavy edges: removing isolated vertices

The parent statement allows isolated vertices. With one present, every clause that asks for
`∀ v, G.degree v = 3` fails, so the four-perfect-matching and heavy-edge exclusions say nothing, and the
statement then contains every cubic snark core plus an isolated vertex (for example the Petersen graph
plus a point), including cores with a heavy edge.

Proved case: we pass to the core `G'` on the vertices of nonzero degree (same edges, same degrees), lift
every excluded structure of `G'` back to `G`, and rerun the merged case split on `G'`: four perfect
matchings (Steffen), a heavy edge on a short cycle, both closed here; a cover of `G'` transfers to `G`
along the inclusion with the same length.

What is left:
* `H1`: the heavy-edge leaf statement (text identical to `R1.H2.R1.H1.R1.H1.R1.H1`);
* `H2`: the parent statement for graphs without isolated vertices.
-/

open Finset SimpleGraph
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1
  (heavy_edge cover_transfer cover_of_near_two_even)
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1 (four_matchings)

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H2_R1

section Core

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (G : SimpleGraph V) [DecidableRel G.Adj] (G' : SimpleGraph W) [DecidableRel G'.Adj]
  (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, G'.Adj a b ↔ G.Adj (f a) (f b))
  (hon : ∀ x, G.degree x ≠ 0 → ∃ a, f a = x)

omit [DecidableEq V] in
lemma adj_core {x y : V} (h : G.Adj x y) : G.degree x ≠ 0 := by
  have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).mpr ⟨y, h⟩
  omega

include hf hadj hon in
lemma degree_core (a : W) : G'.degree a = G.degree (f a) := by
  have e : (G'.neighborFinset a).map ⟨f, hf⟩ = G.neighborFinset (f a) := by
    ext v
    simp only [mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (hadj a b).mp hb
    · intro h
      obtain ⟨b, rfl⟩ := hon v (adj_core G h.symm)
      exact ⟨b, (hadj a b).mpr h, rfl⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← e, card_map]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel G'.Adj] in
include hf in
lemma mem_emb (a : W) (e : Sym2 W) : f a ∈ Sym2.map f e ↔ a ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨b, hb, hab⟩
    rwa [hf hab] at hb
  · intro h; exact ⟨a, h, rfl⟩

include hadj hon in
lemma map_edgeFinset :
    G'.edgeFinset.map ⟨Sym2.map f, Sym2.map.injective hf⟩ = G.edgeFinset := by
  ext e
  simp only [mem_map, mem_edgeFinset, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b => exact (hadj a b).mp he'
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨a, rfl⟩ := hon x (adj_core G he)
      obtain ⟨b, rfl⟩ := hon y (adj_core G he.symm)
      exact ⟨s(a, b), (hadj a b).mpr he, rfl⟩

include hf hadj hon in
lemma card_core : #G'.edgeFinset = #G.edgeFinset := by
  rw [← map_edgeFinset G G' f hf hadj hon, card_map]

include hadj hon in
lemma map_sub {S : Finset (Sym2 W)} (hS : S ⊆ G'.edgeFinset) :
    S.map ⟨Sym2.map f, Sym2.map.injective hf⟩ ⊆ G.edgeFinset := by
  rw [← map_edgeFinset G G' f hf hadj hon]; exact map_subset_map.mpr hS

omit [DecidableEq V] in
lemma iso_not_mem {v : V} (hv : G.degree v = 0) {e : Sym2 V} (he : e ∈ G.edgeFinset) : v ∉ e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    intro hm
    rcases Sym2.mem_iff.mp hm with h | h
    · subst h; exact adj_core G he hv
    · subst h; exact adj_core G he.symm hv

include hadj hon in
lemma even_lift {S : Finset (Sym2 W)} (hS : S ⊆ G'.edgeFinset)
    (h : ∀ a, Even (S.filter (a ∈ ·)).card) :
    ∀ v, Even ((S.map ⟨Sym2.map f, Sym2.map.injective hf⟩).filter (v ∈ ·)).card := by
  intro v
  by_cases hv : G.degree v = 0
  · rw [filter_false_of_mem (fun e he => iso_not_mem G hv (map_sub G G' f hf hadj hon hS he))]
    exact ⟨0, rfl⟩
  · obtain ⟨a, rfl⟩ := hon v hv
    rw [filter_map, card_map]
    have e : S.filter ((f a ∈ ·) ∘ (⟨Sym2.map f, Sym2.map.injective hf⟩ : Sym2 W ↪ Sym2 V)) =
        S.filter (a ∈ ·) := by
      apply filter_congr
      intro e _
      exact mem_emb f hf a e
    rw [e]; exact h a

include hf hadj in
lemma cycles_lift (D : Multiset (Cycle G')) : ∃ D2 : Multiset (Cycle G),
    Arxiv.«2607.06396».totalLength D2 = Arxiv.«2607.06396».totalLength D ∧
    ∀ c ∈ D, ∀ e ∈ c.edges, ∃ d ∈ D2, Sym2.map f e ∈ d.edges := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons c D ih =>
    obtain ⟨D2, hl, hc⟩ := ih
    let φ : G' →g G := ⟨f, fun h => (hadj _ _).mp h⟩
    let d : Cycle G := ⟨f c.base, c.walk.map φ, c.isCycle.map hf⟩
    refine ⟨d ::ₘ D2, ?_, ?_⟩
    · simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons] at hl ⊢
      have : d.length = c.length := Walk.length_map _ _
      omega
    · intro c' hc' e he
      rcases Multiset.mem_cons.mp hc' with h | h
      · subst h
        refine ⟨d, Multiset.mem_cons_self _ _, ?_⟩
        change Sym2.map f e ∈ (c'.walk.map φ).edges
        rw [Walk.edges_map]
        exact List.mem_map_of_mem he
      · obtain ⟨d', hd', hde⟩ := hc c' h e he
        exact ⟨d', Multiset.mem_cons_of_mem hd', hde⟩

include hf hadj hon in
lemma reach_lift (a b : W) : ∀ (x y : V) (_p : (G.deleteEdges {s(f a, f b)}).Walk x y) (x' y' : W),
    f x' = x → f y' = y → (G'.deleteEdges {s(a, b)}).Reachable x' y' := by
  intro x y p
  induction p with
  | nil =>
    intro x' y' hx hy
    rw [hf (hx.trans hy.symm)]
  | @cons u w z h q ih =>
    intro x' y' hx hy
    rw [deleteEdges_adj] at h
    obtain ⟨w', rfl⟩ := hon w (adj_core G h.1.symm)
    refine Reachable.trans (Adj.reachable ?_) (ih w' y' rfl hy)
    rw [deleteEdges_adj]
    subst hx
    refine ⟨(hadj _ _).mpr h.1, fun hm => h.2 ?_⟩
    rw [Set.mem_singleton_iff] at hm ⊢
    have := congrArg (Sym2.map f) hm
    simpa using this

include hf hadj hon in
lemma bridgeless_core (hb : G.IsBridgeless) : G'.IsBridgeless := by
  intro e he hbr
  induction e using Sym2.ind with
  | _ a b =>
    have hadj' : G.Adj (f a) (f b) := (hadj a b).mp he
    apply hb s(f a, f b) hadj'
    rw [isBridge_iff] at hbr ⊢
    rintro ⟨p⟩
    exact hbr (reach_lift G G' f hf hadj hon a b _ _ p a b rfl rfl)

end Core

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∀ v, G.degree v ≠ 2) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ((∀ v, G.degree v = 3) ∧ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∃ c : Cycle G, s(p, q) ∈ c.edges ∧
      15 * c.length ≤ #G.edgeFinset + 20) ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
    ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Child 2: the leaf statement with no isolated vertex added (a genuine cubic snark core without heavy edges). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∃ v, Odd (G.degree v)) → (∀ v, G.degree v ≤ 3) → (∀ v, G.degree v ≠ 2) → (∀ v, G.degree v ≠ 0) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ((∀ v, G.degree v = 3) ∧ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∃ c : Cycle G, s(p, q) ∈ c.edges ∧
      15 * c.length ≤ #G.edgeFinset + 20) ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
    (¬ ((∀ v, G.degree v = 3) ∧ (∃ (p q : V) (M : Fin 3 → Finset (Sym2 V)), G.Adj p q ∧ (∀ x, G.Adj p x → G.Adj q x → False) ∧
      (∀ i, M i ⊆ G.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i)))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- The whole argument on a core `G'` of `G`: same edges via an injective vertex map `f` that hits every
vertex of nonzero degree. -/
lemma core_main (h1 : H1) (h2 : H2) {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, G'.Adj a b ↔ G.Adj (f a) (f b))
    (hon : ∀ x, G.degree x ≠ 0 → ∃ a, f a = x) (hnz : ∀ a, G.degree (f a) ≠ 0)
    (hb : G.IsBridgeless) (hodd : ∃ v, Odd (G.degree v)) (hsub : ∀ v, G.degree v ≤ 3)
    (h2e : ∀ v, G.degree v ≠ 2)
    (htwo : ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card))
    (hnear : ¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  have hdeg := degree_core G G' f hf hadj hon
  have hb' := bridgeless_core G G' f hf hadj hon hb
  have hodd' : ∃ a, Odd (G'.degree a) := by
    obtain ⟨v, hv⟩ := hodd
    have h0 : G.degree v ≠ 0 := by
      intro h; rw [h] at hv; exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) hv
    obtain ⟨a, rfl⟩ := hon v h0
    exact ⟨a, by rw [hdeg]; exact hv⟩
  have hsub' : ∀ a, G'.degree a ≤ 3 := fun a => by rw [hdeg]; exact hsub (f a)
  have h2e' : ∀ a, G'.degree a ≠ 2 := fun a => by rw [hdeg]; exact h2e (f a)
  have hz' : ∀ a, G'.degree a ≠ 0 := fun a => by rw [hdeg]; exact hnz a
  have hme := map_edgeFinset G G' f hf hadj hon
  have hcard := card_core G G' f hf hadj hon
  have htwo' : ¬ ∃ S T : Finset (Sym2 W), S ⊆ G'.edgeFinset ∧
      T ⊆ G'.edgeFinset ∧ S ∪ T = G'.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
    rintro ⟨S, T, hS, hT, hU, hSe, hTe⟩
    refine htwo ⟨S.map ⟨Sym2.map f, Sym2.map.injective hf⟩, T.map ⟨Sym2.map f, Sym2.map.injective hf⟩,
      map_sub G G' f hf hadj hon hS, map_sub G G' f hf hadj hon hT, ?_,
      even_lift G G' f hf hadj hon hS hSe, even_lift G G' f hf hadj hon hT hTe⟩
    rw [← map_union, hU, hme]
  have hnear' : ¬ ∃ (S T : Finset (Sym2 W)) (D : Multiset (Cycle G')),
      S ⊆ G'.edgeFinset ∧ T ⊆ G'.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G'.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G'.edgeFinset := by
    rintro ⟨S, T, D, hS, hT, hSe, hTe, hD, hl⟩
    obtain ⟨D2, hl2, hD2⟩ := cycles_lift G G' f hf hadj D
    refine hnear ⟨S.map ⟨Sym2.map f, Sym2.map.injective hf⟩, T.map ⟨Sym2.map f, Sym2.map.injective hf⟩,
      D2, map_sub G G' f hf hadj hon hS, map_sub G G' f hf hadj hon hT,
      even_lift G G' f hf hadj hon hS hSe, even_lift G G' f hf hadj hon hT hTe, ?_, ?_⟩
    · intro e he hn
      rw [← hme, mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      have hn' : e' ∉ S ∪ T := by
        intro hm
        apply hn
        rw [← map_union]
        exact mem_map_of_mem _ hm
      obtain ⟨c, hc, hce⟩ := hD e' he' hn'
      exact hD2 c hc e' hce
    · rw [hl2, ← hcard]; exact hl
  -- a 7/5 cover of the core transfers to `G`
  suffices hc : ∃ C : Multiset (Cycle G'), Arxiv.«2607.06396».IsCycleCover G' C ∧
      5 * Arxiv.«2607.06396».totalLength C ≤ 7 * #G'.edgeFinset by
    obtain ⟨C', hC', hl'⟩ := hc
    obtain ⟨C, hC, hl⟩ := cover_transfer G G' ⟨f, fun h => (hadj _ _).mp h⟩
      (fun e₁ _ e₂ _ h => Sym2.map.injective hf h)
      (fun e he => by
        have he2 : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
        rw [← hme, mem_map] at he2
        obtain ⟨e', he', rfl⟩ := he2
        exact ⟨e', mem_edgeFinset.mp he', rfl⟩) C' hC'
    refine ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G C).mpr ?_⟩
    rw [← hcard]; omega
  -- the merged case split, rerun on the core
  by_cases h4 : (∀ v, G'.degree v = 3) ∧ ∃ M : Fin 4 → Finset (Sym2 W),
      (∀ i, M i ⊆ G'.edgeFinset) ∧ (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧
      (∀ e ∈ G'.edgeFinset, ∃ i, e ∈ M i)
  · obtain ⟨hcub, M, hM, hpm, hcov⟩ := h4
    obtain ⟨C, hC, hl⟩ := four_matchings G' hcub M hM hpm hcov
    exact ⟨C, hC, by omega⟩
  by_cases hh : (∀ v, G'.degree v = 3) ∧ (∃ (p q : W) (M : Fin 3 → Finset (Sym2 W)), G'.Adj p q ∧
      (∃ c : Cycle G', s(p, q) ∈ c.edges ∧ 15 * c.length ≤ #G'.edgeFinset + 20) ∧
      (∀ x, G'.Adj p x → G'.Adj q x → False) ∧
      (∀ i, M i ⊆ G'.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G'.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i))
  · obtain ⟨hc, p, q, M, hpq, ⟨c, hcpq, hcl⟩, hnc, hM, hdj, hcol, hav, hcov⟩ := hh
    obtain ⟨S, T, hS, hT, hSe, hTe, hST⟩ := heavy_edge G' hc p q hpq hnc M hM hdj hcol hav hcov
    by_cases hin : s(p, q) ∈ S ∪ T
    · exfalso
      refine htwo' ⟨S, T, hS, hT, ?_, hSe, hTe⟩
      apply Subset.antisymm (union_subset hS hT)
      intro e he
      by_contra hn
      exact hn ((hST e he hn) ▸ hin)
    · obtain ⟨C, hC, hl⟩ := cover_of_near_two_even G' S T hS hT hSe hTe {c}
        (fun e he hn => ⟨c, Multiset.mem_singleton_self _, (hST e he hn) ▸ hcpq⟩)
      refine ⟨C, hC, ?_⟩
      have hsub2 : S ∪ T ⊆ G'.edgeFinset.erase s(p, q) := by
        intro e he
        exact mem_erase.mpr ⟨fun h => hin (h ▸ he), union_subset hS hT he⟩
      have hU := card_le_card hsub2
      have hpqE : s(p, q) ∈ G'.edgeFinset := mem_edgeFinset.mpr hpq
      rw [card_erase_of_mem hpqE] at hU
      have hE1 : 1 ≤ #G'.edgeFinset := card_pos.mpr ⟨_, hpqE⟩
      have hlc : Arxiv.«2607.06396».totalLength ({c} : Multiset (Cycle G')) = c.length := by
        simp [Arxiv.«2607.06396».totalLength]
      rw [hlc] at hl
      omega
  by_cases hx : (∀ v, G'.degree v = 3) ∧ (∃ (p q : W) (M : Fin 3 → Finset (Sym2 W)), G'.Adj p q ∧
      (∀ x, G'.Adj p x → G'.Adj q x → False) ∧
      (∀ i, M i ⊆ G'.edgeFinset) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card ≤ 1) ∧ (∀ i, ∀ e ∈ M i, p ∉ e ∧ q ∉ e) ∧
      (∀ e ∈ G'.edgeFinset, p ∉ e → q ∉ e → ∃ i, e ∈ M i))
  · obtain ⟨C, hC, hl⟩ := h1 W G' hb' hodd' hsub' h2e' htwo' hnear' h4 hh hx
    exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff _ C).mp hl⟩
  · obtain ⟨C, hC, hl⟩ := h2 W G' hb' hodd' hsub' h2e' hz' htwo' hnear' h4 hh hx
    exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff _ C).mp hl⟩

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ G _ hb hodd hsub h2e htwo hnear _ _ _
  exact core_main h1 h2 G (G.comap (Subtype.val : {v : V // G.degree v ≠ 0} → V)) Subtype.val
    Subtype.val_injective (fun _ _ => Iff.rfl) (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun a => a.2)
    hb hodd hsub h2e htwo hnear

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H2_R1
