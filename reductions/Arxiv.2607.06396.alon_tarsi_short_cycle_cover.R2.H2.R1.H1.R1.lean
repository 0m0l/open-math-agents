import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1
-- Credit: @zepedroc

/-!
# Fan's vertex-cover bound for bipartite graphs

Induct on the number of edges. Split at a separator of size at most one
(Diestel, *Graph Theory*, §3.1), or pass to a proper bridgeless subgraph
with the same non-isolated vertices (Raspaud, *Postman tours and cycle covers*,
Corollary 1.6). The classical five-thirds edge-cover bound handles the
sparse case. Fan's theorem implies the remaining minimal dense case:
the union of the cycles in a vertex cover is a bridgeless subgraph with
the same non-isolated vertices, so it contains every edge by minimality.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1

noncomputable section

/-- Splitting along a separator of size at most one keeps each side bridgeless. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless →
    (∃ (x : V) (S : Set V) (u v : V),
      u ≠ x ∧ v ≠ x ∧ u ∈ G.support ∧ v ∈ G.support ∧ u ∈ S ∧ v ∉ S ∧
      ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)) →
    ∃ (A B : SimpleGraph V), A < G ∧ B < G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧ A ⊔ B = G ∧
      (A.support ∩ B.support).ncard ≤ 1

/-- The five-thirds bound of Bermond, Jackson and Jaeger (JCTB 35, 1983, 297–308)
and Alon and Tarsi (SIAM J. Alg. Disc. Meth. 6, 1985, 345–350). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      3 * totalLength C ≤ 5 * G.edgeFinset.card

/-- Fan's residual case on dense bipartite graphs with inseparable support and
no proper bridgeless subgraph on that support (JCTB 74, 1998, 353–367). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.edgeFinset.Nonempty →
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    6 * G.support.ncard < 5 * G.edgeFinset.card + 6 →
    (¬ ∃ (x : V) (S : Set V) (u v : V),
      u ≠ x ∧ v ≠ x ∧ u ∈ G.support ∧ v ∈ G.support ∧ u ∈ S ∧ v ∉ S ∧
      ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)) →
    (∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C + 2 ≤ 2 * G.support.ncard

variable {V : Type} {G A B : SimpleGraph V}

private theorem support_ncard_eq [Fintype V] [DecidableRel G.Adj] :
    G.support.ncard = (univ.filter fun v => G.degree v ≠ 0).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp [← Nat.pos_iff_ne_zero, G.degree_pos_iff_mem_support]

private theorem support_union (h : A ⊔ B = G) :
    A.support ∪ B.support = G.support := by
  ext v
  simp only [Set.mem_union, SimpleGraph.mem_support]
  rw [← h]
  change ((∃ w, A.Adj v w) ∨ ∃ w, B.Adj v w) ↔ ∃ w, A.Adj v w ∨ B.Adj v w
  exact exists_or.symm

private theorem edgeCover_covers_support [Fintype V] [DecidableRel G.Adj]
    {C : Multiset (Cycle G)} (hC : IsCycleCover G C) {v : V} (hv : v ∈ G.support) :
    ∃ c ∈ C, v ∈ c.walk.support := by
  obtain ⟨w, hvw⟩ := G.mem_support.mp hv
  obtain ⟨c, hc, he⟩ := hC s(v, w) (mem_edgeFinset.mpr hvw)
  exact ⟨c, hc, c.walk.fst_mem_support_of_mem_edges he⟩

-- The cycle lift is the mapLe construction used in @sovrana's Veblen proof.
private theorem lift_cover (h : A ≤ G) (C : Multiset (Cycle A)) :
    ∃ D : Multiset (Cycle G), totalLength D = totalLength C ∧
      ∀ v, (∃ c ∈ C, v ∈ c.walk.support) → ∃ d ∈ D, v ∈ d.walk.support := by
  let f (c : Cycle A) : Cycle G := ⟨c.base, c.walk.mapLe h, by simpa using c.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · simp only [totalLength, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun c _ => Walk.length_mapLe h c.walk
  · rintro v ⟨c, hc, hv⟩
    exact ⟨f c, Multiset.mem_map_of_mem f hc, by simpa [f] using hv⟩

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1.H1 := by
  intro hsplit hsparse hdense V _ _ G _ hbr hedge hbip
  suffices cover : ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.IsBridgeless → G.edgeFinset.Nonempty →
      (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
      ∃ C : Multiset (Cycle G), (∀ v ∈ G.support, ∃ c ∈ C, v ∈ c.walk.support) ∧
        totalLength C + 2 ≤ 2 * G.support.ncard by
    obtain ⟨C, hC, hlen⟩ := cover _ G rfl hbr hedge hbip
    rw [support_ncard_eq] at hlen
    exact ⟨C, fun v hv => hC v ((G.degree_pos_iff_mem_support v).mp (Nat.pos_of_ne_zero hv)),
      hlen⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hbr hedge ⟨side, hside⟩
    have recurse (A : SimpleGraph V) [DecidableRel A.Adj] (hA : A < G)
        (hb : A.IsBridgeless) (he : A.edgeFinset.Nonempty) :
        ∃ D : Multiset (Cycle G), (∀ v ∈ A.support, ∃ c ∈ D, v ∈ c.walk.support) ∧
          totalLength D + 2 ≤ 2 * A.support.ncard := by
      have hlt : A.edgeFinset.card < m := hm ▸ card_lt_card (edgeFinset_strict_mono hA)
      obtain ⟨C, hC, hl⟩ := ih _ hlt A rfl hb he ⟨side, fun u v huv => hside u v (hA.le huv)⟩
      obtain ⟨D, hlD, hD⟩ := lift_cover hA.le C
      exact ⟨D, fun v hv => hD v (hC v hv), hlD ▸ hl⟩
    by_cases hd : 5 * G.edgeFinset.card + 6 ≤ 6 * G.support.ncard
    · obtain ⟨C, hC, hl⟩ := hsparse V G hbr
      exact ⟨C, fun _ => edgeCover_covers_support hC, by omega⟩
    by_cases hsep : ∃ (x : V) (S : Set V) (u v : V),
        u ≠ x ∧ v ≠ x ∧ u ∈ G.support ∧ v ∈ G.support ∧ u ∈ S ∧ v ∉ S ∧
        ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)
    · obtain ⟨A, B, hA, hB, hbrA, hbrB, heA, heB, hsup, hcap⟩ := hsplit V G hbr hsep
      obtain ⟨C, hC, hlC⟩ := recurse A hA hbrA heA
      obtain ⟨D, hD, hlD⟩ := recurse B hB hbrB heB
      have hu := support_union hsup
      refine ⟨C + D, ?_, ?_⟩
      · intro v hv
        rw [← hu, Set.mem_union] at hv
        rcases hv with hv | hv
        · obtain ⟨c, hc, hcv⟩ := hC v hv
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hcv⟩
        · obtain ⟨d, hc, hdv⟩ := hD v hv
          exact ⟨d, Multiset.mem_add.mpr (Or.inr hc), hdv⟩
      · have hcard := Set.ncard_union_add_ncard_inter A.support B.support
        rw [hu] at hcard
        rw [totalLength_add]
        omega
    by_cases hproper : ∃ (A : SimpleGraph V), A < G ∧ A.IsBridgeless ∧ G.support ⊆ A.support
    · obtain ⟨A, hA, hbrA, hactive⟩ := hproper
      have heA : A.edgeFinset.Nonempty := by
        obtain ⟨e, he⟩ := hedge
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := mem_edgeFinset.mp he
          obtain ⟨w, huw⟩ := A.mem_support.mp (hactive huv.mem_support_left)
          exact ⟨s(u, w), mem_edgeFinset.mpr huw⟩
      obtain ⟨C, hC, hl⟩ := recurse A hA hbrA heA
      have hcard : A.support.ncard ≤ G.support.ncard := Set.ncard_le_ncard (support_mono hA.le)
      exact ⟨C, fun v hv => hC v (hactive hv), by omega⟩
    have hmin (A : SimpleGraph V) (hA : A ≤ G) (hb : A.IsBridgeless)
        (hv : G.support ⊆ A.support) : A = G := by
      by_contra hne
      exact hproper ⟨A, lt_of_le_of_ne hA hne, hb, hv⟩
    obtain ⟨C, hC, hl⟩ := hdense V G hbr hedge ⟨side, hside⟩ (Nat.lt_of_not_ge hd) hsep hmin
    exact ⟨C, fun _ => edgeCover_covers_support hC, hl⟩

end

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1
