import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
The Petersen graph and the two Blanuša snarks admit even edge covers
of total size 21, 37, and 37. The Blanuša edge lists follow the labellings
of SageMath 10.8, with the second graph relabelled by (u,i) ↦ 8u+i and
its two remaining vertices labelled 16 and 17. The four rows for each
graph are verified from their explicit edge lists.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

open Finset SimpleGraph

private def edgePairs {n : ℕ} (pairs : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (pairs.map fun p => s(p.1, p.2)).toFinset

private def cycleEdges {n : ℕ} (vertices : List (Fin n)) : Finset (Sym2 (Fin n)) :=
  edgePairs (vertices.zip (vertices.tail ++ vertices.take 1))

private def CheckedRows {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (rows : Fin 4 → Finset (Sym2 (Fin n))) : Prop :=
  (∀ i, rows i ⊆ E ∧ ∀ v, Even ((rows i).filter (v ∈ ·)).card) ∧
  (∀ e ∈ E, ∃ i, e ∈ rows i) ∧
  5 * ((List.ofFn rows).map Finset.card).sum ≤ 7 * E.card

private def petersenEdges : Finset (Sym2 (Fin 10)) :=
  edgePairs [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3),
    (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8),
    (6, 8), (6, 9), (7, 9)]

private def petersenRows : Fin 4 → Finset (Sym2 (Fin 10)) :=
  ![cycleEdges [0, 1, 2, 3, 8, 5],
    cycleEdges [2, 3, 4, 9, 7],
    cycleEdges [0, 1, 6, 9, 4],
    cycleEdges [5, 7, 9, 6, 8]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem petersenChecked : CheckedRows petersenEdges petersenRows := by
  unfold CheckedRows
  decide

private def blanusaFirstEdges : Finset (Sym2 (Fin 18)) :=
  edgePairs [(0, 1), (0, 5), (0, 16), (1, 2), (1, 17), (2, 3),
    (2, 14), (3, 4), (3, 8), (4, 5), (4, 17), (5, 6),
    (6, 7), (6, 11), (7, 8), (7, 17), (8, 9), (9, 10),
    (9, 13), (10, 11), (10, 15), (11, 12), (12, 13), (12, 16),
    (13, 14), (14, 15), (15, 16)]

private def blanusaFirstRows : Fin 4 → Finset (Sym2 (Fin 18)) :=
  ![cycleEdges [0, 1, 2, 3, 4, 17, 7, 8, 9, 13, 12, 11, 6, 5],
    cycleEdges [9, 10, 15, 14, 13],
    cycleEdges [10, 11, 12, 16, 15],
    cycleEdges [0, 1, 17, 4, 5, 6, 7, 8, 3, 2, 14, 15, 16]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem blanusaFirstChecked : CheckedRows blanusaFirstEdges blanusaFirstRows := by
  unfold CheckedRows
  decide

private def blanusaSecondEdges : Finset (Sym2 (Fin 18)) :=
  edgePairs [(0, 1), (0, 4), (0, 16), (1, 2), (1, 7), (2, 3),
    (2, 5), (3, 4), (3, 17), (4, 6), (5, 6), (5, 15),
    (6, 7), (7, 13), (8, 9), (8, 12), (8, 14), (9, 10),
    (9, 17), (10, 11), (10, 15), (11, 12), (11, 13), (12, 16),
    (13, 14), (14, 15), (16, 17)]

private def blanusaSecondRows : Fin 4 → Finset (Sym2 (Fin 18)) :=
  ![cycleEdges [0, 1, 2, 3, 4, 6, 7, 13, 11, 12, 8, 9, 17, 16],
    cycleEdges [0, 1, 7, 13, 14, 15, 5, 6, 4],
    cycleEdges [8, 9, 10, 15, 14],
    cycleEdges [2, 3, 17, 16, 12, 11, 10, 15, 5]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem blanusaSecondChecked : CheckedRows blanusaSecondEdges blanusaSecondRows := by
  unfold CheckedRows
  decide

private def EvenCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ rows : List (Finset (Sym2 V)),
    (∀ S ∈ rows, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ S ∈ rows, e ∈ S) ∧
    5 * (rows.map Finset.card).sum ≤ 7 * G.edgeFinset.card

private theorem transportRows {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin n ↪ V)
    {E : Finset (Sym2 (Fin n))} {rows : Fin 4 → Finset (Sym2 (Fin n))}
    (hEdges : G.edgeFinset = E.map f.sym2Map) (hRows : CheckedRows E rows) :
    EvenCover G := by
  classical
  obtain ⟨hValid, hCover, hCost⟩ := hRows
  let lift (S : Finset (Sym2 (Fin n))) : Finset (Sym2 V) := S.map f.sym2Map
  have mapIncidence (v : V) (e : Sym2 (Fin n)) :
      v ∈ f.sym2Map e ↔ ∃ w ∈ e, f w = v :=
    Sym2.mem_map
  refine ⟨(List.ofFn rows).map lift, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hEdges]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_map_of_mem _ ((hValid i).1 ha)
    · intro v
      by_cases hv : v ∈ Set.range f
      · obtain ⟨w, rfl⟩ := hv
        have hfilter : ((lift (rows i)).filter (f w ∈ ·)) =
            lift ((rows i).filter (w ∈ ·)) := by
          change ((rows i).map f.sym2Map).filter (f w ∈ ·) =
            ((rows i).filter (w ∈ ·)).map f.sym2Map
          rw [Finset.filter_map]
          apply congrArg (fun T : Finset (Sym2 (Fin n)) => T.map f.sym2Map)
          apply Finset.filter_congr
          intro e _
          change f w ∈ f.sym2Map e ↔ w ∈ e
          rw [mapIncidence]
          constructor
          · rintro ⟨u, hu, he⟩
            exact f.injective he ▸ hu
          · exact fun h => ⟨w, h, rfl⟩
        rw [hfilter]
        simpa only [lift, Finset.card_map] using (hValid i).2 w
      · have hz : ((lift (rows i)).filter (v ∈ ·)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨heS, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp heS
          obtain ⟨w, _, rfl⟩ := (mapIncidence v a).mp hve
          exact hv ⟨w, rfl⟩
        simp [hz]
  · intro e he
    rw [hEdges] at he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨i, hi⟩ := hCover a ha
    exact ⟨lift (rows i), List.mem_map.mpr ⟨rows i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩,
      Finset.mem_map_of_mem _ hi⟩
  · rw [List.map_map, hEdges, Finset.card_map]
    change 5 * ((List.ofFn rows).map fun S => (S.map f.sym2Map).card).sum ≤ 7 * E.card
    simpa only [Finset.card_map] using hCost

private def KnownSmallSnark {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∃ f : Fin 10 ↪ V, G.edgeFinset = petersenEdges.map f.sym2Map) ∨
  (∃ f : Fin 18 ↪ V, G.edgeFinset = blanusaFirstEdges.map f.sym2Map) ∨
  (∃ f : Fin 18 ↪ V, G.edgeFinset = blanusaSecondEdges.map f.sym2Map)

private noncomputable def CutSize {V : Type} (G : SimpleGraph V) (S : Set V) : ℕ :=
  ({e : Sym2 V | ∃ a b, e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b} : Set (Sym2 V)).ncard

private def ContainsCycle {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S

/-- The remaining core on fewer than 18 vertices, after excluding the labelled cases. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v = 3) → G.edgeFinset.card < 30 →
    Nonempty V → G.Connected → G.CliqueFree 3 →
    (∀ L, ContainsCycle G L → ContainsCycle G Lᶜ → 4 ≤ CutSize G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card)) →
    Fintype.card V < 18 → ¬ KnownSmallSnark G → EvenCover G

/-- The remaining core on at least 18 vertices, after excluding the labelled cases. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v = 3) → G.edgeFinset.card < 30 →
    Nonempty V → G.Connected → G.CliqueFree 3 →
    (∀ L, ContainsCycle G L → ContainsCycle G Lᶜ → 4 ≤ CutSize G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card)) →
    18 ≤ Fintype.card V → ¬ KnownSmallSnark G → EvenCover G

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  classical
  intro small large V _ _ G _ hbr hc he hn hconn hf hk htwo
  by_cases h : KnownSmallSnark G
  · rcases h with ⟨f, hE⟩ | ⟨f, hE⟩ | ⟨f, hE⟩
    · exact transportRows G f hE petersenChecked
    · exact transportRows G f hE blanusaFirstChecked
    · exact transportRows G f hE blanusaSecondChecked
  · by_cases hs : Fintype.card V < 18
    · exact small V G hbr hc he hn hconn hf hk htwo hs h
    · exact large V G hbr hc he hn hconn hf hk htwo (by omega) h

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
