import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

/-!
The elementary final step in passing from five covering matchings to a
Fulkerson cover: if each edge occurs once or twice, the once-covered edges
themselves form the required sixth matching. The two remaining tasks are
finding a five-matching cover and removing any triple-covered edges.

For the equivalence of the conjectures see G. Mazzuoccolo (2011),
https://doi.org/10.1002/jgt.20545.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture Finset
open scoped BigOperators

open Classical in
private theorem fromFiveCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G)
    (M : Fin 5 → G.Subgraph) (hM : ∀ i, (M i).IsPerfectMatching)
    (hcount : ∀ e ∈ G.edgeSet,
      1 ≤ (univ.filter fun i => e ∈ (M i).edgeSet).card ∧
      (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  let q : Sym2 V → ℕ := fun e => (univ.filter fun i => e ∈ (M i).edgeSet).card
  have hbounds (e : Sym2 V) (he : e ∈ G.edgeSet) : 1 ≤ q e ∧ q e ≤ 2 :=
    hcount e he
  let S : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => G.Adj v w ∧ q s(v, w) = 1
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro v w h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap (a := w) (b := v), h.2]⟩⟩ }
  have incidenceCount (v : V) (i : Fin 5) :
      ((G.neighborFinset v).filter fun w => (M i).Adj v w).card = 1 := by
    rw [Finset.card_eq_one_iff_existsUnique]
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM i)) v
    refine ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr ((M i).adj_sub hw), hw⟩, ?_⟩
    intro z hz
    exact huniq z (Finset.mem_filter.mp hz).2
  have rowSum (v : V) : (∑ w ∈ G.neighborFinset v, q s(v, w)) = 5 := by
    calc
      (∑ w ∈ G.neighborFinset v, q s(v, w)) =
          ∑ i : Fin 5, ((G.neighborFinset v).filter fun w => (M i).Adj v w).card := by
        simp only [q, Finset.card_filter, Subgraph.mem_edgeSet]
        rw [Finset.sum_comm]
      _ = 5 := by simp [incidenceCount]
  have hS : S.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    let found := (G.neighborFinset v).filter fun w => q s(v, w) = 1
    have hsum : (∑ w ∈ G.neighborFinset v,
        (q s(v, w) + if q s(v, w) = 1 then 1 else 0)) = 2 * (G.neighborFinset v).card := by
      calc
        _ = ∑ w ∈ G.neighborFinset v, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro w hw
          have he : s(v, w) ∈ G.edgeSet :=
            G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)
          obtain ⟨lo, hi⟩ := hbounds _ he
          split <;> omega
        _ = _ := by simp [Nat.mul_comm]
    have hfound : found.card = 1 := by
      rw [Finset.sum_add_distrib, rowSum, ← Finset.card_filter,
        G.card_neighborFinset_eq_degree v, hcubic v] at hsum
      change 5 + found.card = 2 * 3 at hsum
      omega
    have hmembers (w : V) : w ∈ found ↔ S.Adj v w := by
      simp [found, S, G.mem_neighborFinset]
    obtain ⟨w, hw, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hfound
    exact ⟨w, (hmembers w).mp hw, fun z hz => huniq z ((hmembers z).mpr hz)⟩
  have hSedge : ∀ e ∈ G.edgeSet, e ∈ S.edgeSet ↔ q e = 1 := by
    refine Sym2.ind (fun v w => ?_)
    intro he
    change G.Adj v w ∧ q s(v, w) = 1 ↔ q s(v, w) = 1
    exact and_iff_right (G.mem_edgeSet.mp he)
  let N : Fin 6 → G.Subgraph := Fin.snoc M S
  refine ⟨N, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (N (Fin.last 5)).IsPerfectMatching
      have hlast : N (Fin.last 5) = S :=
        Fin.snoc_last (α := fun _ : Fin 6 => G.Subgraph) (x := S) (p := M)
      rw [hlast]
      exact hS
    · simpa [N] using hM j
  · intro e he
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [N, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.card_filter]
    change q e + (if e ∈ S.edgeSet then 1 else 0) = 2
    rw [hSedge e he]
    obtain ⟨lo, hi⟩ := hbounds e he
    split <;> omega

/-- Five covering matchings in the connected non-three-edge-colorable case. -/
def H1 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- Refine a five-matching cover to cap each edge's multiplicity at two. -/
def H2 : Prop := by
  classical
  exact ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet,
        1 ≤ (univ.filter fun i => e ∈ (M i).edgeSet).card ∧
        (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H2 := by
  intro five refineFive m G _ hm connected cubic bridgeless noColor
  obtain ⟨M, hM, hcount⟩ := refineFive m G hm connected cubic bridgeless noColor
    (five m G hm connected cubic bridgeless noColor)
  exact fromFiveCover G cubic M hM hcount

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1
