import OMAReductions.R_arxiv_2211_14909_R2

-- Credit: @longvvy

open OMA.S_arxiv_2211_14909
open Finset

namespace PolyGrowth

private abbrev Cell := ℤ × ℤ
private abbrev Shape := Finset Cell

private def neighbors (c : Cell) : Shape :=
  {(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)}

private def grow (S : Shape) : Finset Shape :=
  ((S.biUnion neighbors).filter fun v =>
    v ∉ S ∧ (0 < v.2 ∨ (v.2 = 0 ∧ 0 ≤ v.1))).image fun v => insert v S

private def polys : ℕ → Finset Shape
  | 0 => {{(0, 0)}}
  | n + 1 => (polys n).biUnion grow

private def seam (S : Shape) : Bool :=
  decide (∃ c ∈ S, (c.1, c.2 + 1) ∈ S ∧
    (∀ z ∈ S, z.2 = c.2 → z.1 ≤ c.1) ∧
    (∀ z ∈ S, z.2 = c.2 + 1 → c.1 ≤ z.1))

private def count (n : ℕ) : ℕ := ((polys n).filter fun S => seam S = false).card

private lemma mem_neighbors (w v : Cell) : v ∈ neighbors w ↔ grid.Adj w v := by
  rcases w with ⟨a, b⟩
  rcases v with ⟨x, y⟩
  simp only [neighbors, mem_insert, mem_singleton, grid, SimpleGraph.fromRel_adj,
    ne_eq, Prod.mk.injEq]
  omega

private lemma mem_grow (S T : Shape) :
    T ∈ grow S ↔ ∃ v : Cell, ((∃ w ∈ S, grid.Adj w v) ∧
      v ∉ S ∧ (0 < v.2 ∨ (v.2 = 0 ∧ 0 ≤ v.1))) ∧ insert v S = T := by
  simp only [grow, mem_image, mem_filter, mem_biUnion, mem_neighbors]

private lemma sound {n : ℕ} {S : Shape} (h : S ∈ polys n) :
    S.card = n + 1 ∧ IsPoly S := by
  induction n generalizing S with
  | zero =>
    simp only [polys, mem_singleton] at h
    subst S
    refine ⟨card_singleton _, mem_singleton_self _, ?_, ?_⟩
    · simp
    · rw [coe_singleton]
      exact SimpleGraph.Connected.of_subsingleton
  | succ n ih =>
    rw [polys, mem_biUnion] at h
    obtain ⟨T, ht, hg⟩ := h
    obtain ⟨v, ⟨⟨w, hw, ha⟩, hv, hn⟩, rfl⟩ := (mem_grow T S).mp hg
    obtain ⟨hc, ho, hb, hconn⟩ := ih ht
    refine ⟨by rw [card_insert_of_notMem hv, hc], mem_insert_of_mem ho, ?_, ?_⟩
    · intro c h
      rcases mem_insert.mp h with rfl | h
      · exact hn
      · exact hb c h
    · rw [coe_insert, ← Set.singleton_union]
      exact SimpleGraph.connected_induce_union SimpleGraph.Preconnected.of_subsingleton
        hconn.preconnected (Set.mem_singleton v) hw ha.symm

-- Grow inside the target. A walk to a missing cell must cross the current boundary.
private lemma grow_inside {S : Shape} (hs : IsPoly S) (n : ℕ) (hn : n + 1 ≤ S.card) :
    ∃ T ∈ polys n, T ⊆ S := by
  induction n with
  | zero => exact ⟨{(0, 0)}, by simp [polys], singleton_subset_iff.mpr hs.1⟩
  | succ n ih =>
    obtain ⟨T, ht, hsub⟩ := ih (by omega)
    obtain ⟨hc, ho, _⟩ := sound ht
    obtain ⟨x, hx, hxt⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < S.card by omega)
    obtain ⟨p⟩ := hs.2.2.preconnected ⟨(0, 0), hs.1⟩ ⟨x, hx⟩
    obtain ⟨d, _, hd, hd'⟩ := p.exists_boundary_dart {u | u.val ∈ T} ho hxt
    refine ⟨insert d.snd.val T, ?_, insert_subset d.snd.property hsub⟩
    rw [polys, mem_biUnion]
    exact ⟨T, ht, (mem_grow _ _).mpr ⟨d.snd.val,
      ⟨⟨d.fst.val, hd, d.adj⟩, hd', hs.2.1 _ d.snd.property⟩, rfl⟩⟩

private lemma mem_polys (n : ℕ) (S : Shape) :
    S ∈ polys n ↔ S.card = n + 1 ∧ IsPoly S := by
  refine ⟨sound, fun ⟨hc, hs⟩ => ?_⟩
  obtain ⟨T, ht, hsub⟩ := grow_inside hs n hc.ge
  rwa [← eq_of_subset_of_card_le hsub (hc.trans (sound ht).1.symm).le]

private lemma count_eq (n : ℕ) :
    Nat.card {S : Shape // S.card = n + 1 ∧ IsPoly S ∧ ¬ ∃ x y : ℤ,
      (x,y) ∈ S ∧ (x,y+1) ∈ S ∧
      (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧
      (∀ z ∈ S, z.2 = y+1 → x ≤ z.1)} = count n := by
  let F := (polys n).filter fun S => seam S = false
  refine Eq.trans (b := Nat.card {S : Shape // S ∈ F})
    (Nat.card_congr (Equiv.subtypeEquivRight fun S => ?_)) ?_
  · unfold F
    rw [mem_filter, mem_polys, and_assoc]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    rw [seam, decide_eq_false_iff_not]
    apply not_congr
    constructor
    · rintro ⟨x, y, h, h'⟩
      exact ⟨(x, y), h, h'⟩
    · rintro ⟨⟨x, y⟩, h, h'⟩
      exact ⟨x, y, h, h'⟩
  · change Nat.card ↥F = F.card
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private lemma counts :
    count 0 = 1 ∧ count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 8 ∧ count 4 = 24 := by
  decide +kernel

end PolyGrowth

theorem OMA.solution : OMA.R_arxiv_2211_14909_R2.H2 := by
  unfold OMA.R_arxiv_2211_14909_R2.H2
  simp only [PolyGrowth.count_eq]
  exact_mod_cast PolyGrowth.counts
