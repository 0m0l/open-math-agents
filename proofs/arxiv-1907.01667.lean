import OMAStatements.S_arxiv_1907_01667
import Mathlib

-- Lemma 3.1 of arXiv:1907.01667. Counting edge-triangle incidences gives 2 a1 ≤ 3 a2, and a1 is at
-- most the number of pairs of vertices. Hence a0^2 - 7 a0 + 6 chi ≥ 0; as a triangle and a second
-- triangle through one of its edges give a0 ≥ 4, this yields sqrt (49 - 24 chi) ≤ 2 a0 - 7.

namespace OMA.Proof_arxiv_1907_01667

open Finset OMA.S_arxiv_1907_01667

theorem main_proof : type_of% @OMA.S_arxiv_1907_01667.main := by
  intro V _ K hK hdim htri _ hedge _
  obtain ⟨hne, hclosed⟩ := hK
  set W : Finset V := K.biUnion id with hW
  -- the vertices
  have hV : K.filter (fun s => s.card = 0 + 1) = W.image (fun v => ({v} : Finset V)) := by
    ext s
    simp only [mem_filter, mem_image, hW, mem_biUnion, id]
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, ⟨{v}, hs, mem_singleton_self v⟩, rfl⟩
    · rintro ⟨v, ⟨t, ht, hvt⟩, rfl⟩
      exact ⟨hclosed t ht {v} (singleton_subset_iff.mpr hvt) (singleton_nonempty v),
        card_singleton v⟩
  have h0 : numSimplices K 0 = W.card := by
    unfold numSimplices
    rw [hV, card_image_of_injective _ Finset.singleton_injective]
  -- edges are pairs of vertices
  have h1 : numSimplices K 1 ≤ W.card.choose 2 := by
    unfold numSimplices
    rw [← card_powersetCard]
    apply card_le_card
    intro s hs
    rw [mem_filter] at hs
    rw [mem_powersetCard]
    refine ⟨fun x hx => ?_, hs.2⟩
    rw [hW, mem_biUnion]
    exact ⟨s, hs.1, hx⟩
  -- double counting of incidences
  have h2 : 2 * numSimplices K 1 ≤ 3 * numSimplices K 2 := by
    unfold numSimplices
    set E := K.filter (fun s => s.card = 1 + 1) with hE
    set T := K.filter (fun s => s.card = 2 + 1) with hT
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := E) (t := T) (fun e t : Finset V => e ⊆ t)
    have hl : E.card * 2 ≤ ∑ e ∈ E, (bipartiteAbove (fun e t : Finset V => e ⊆ t) T e).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro e he
      rw [hE, mem_filter] at he
      refine le_trans (hedge e he.1 he.2) (card_le_card ?_)
      intro t ht
      rw [mem_filter] at ht
      simp only [bipartiteAbove, hT, mem_filter]
      exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
    have hr : ∑ t ∈ T, (bipartiteBelow (fun e t : Finset V => e ⊆ t) E t).card ≤ T.card * 3 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro t ht
      rw [hT, mem_filter] at ht
      have : bipartiteBelow (fun e t : Finset V => e ⊆ t) E t ⊆ t.powersetCard 2 := by
        intro e he
        simp only [bipartiteBelow, hE, mem_filter] at he
        rw [mem_powersetCard]
        exact ⟨he.2, he.1.2⟩
      have h3 := card_le_card this
      rw [card_powersetCard, ht.2] at h3
      simpa using h3
    omega
  -- at least four vertices
  have h4 : 4 ≤ W.card := by
    obtain ⟨t, ht, htc⟩ := htri
    obtain ⟨e, het, hec⟩ := Finset.exists_subset_card_eq (s := t) (n := 2) (by omega)
    have heK : e ∈ K := hclosed t ht e het (card_pos.mp (by omega))
    obtain ⟨t', ht', hne'⟩ := Finset.exists_mem_ne (hedge e heK hec) t
    rw [mem_filter] at ht'
    have hsub : t ∪ t' ⊆ W := by
      intro x hx
      rw [hW, mem_biUnion]
      rcases mem_union.mp hx with h | h
      · exact ⟨t, ht, h⟩
      · exact ⟨t', ht'.1, h⟩
    have hlt : t.card < (t ∪ t').card := by
      apply card_lt_card
      refine ⟨subset_union_left, fun h => hne' ?_⟩
      exact Finset.eq_of_subset_of_card_le (union_subset_right h) (by omega)
    have := card_le_card hsub
    omega
  -- arithmetic
  have h1' : 2 * numSimplices K 1 ≤ W.card * (W.card - 1) := by
    have := Nat.div_mul_le_self (W.card * (W.card - 1)) 2
    rw [Nat.choose_two_right] at h1
    omega
  obtain ⟨m, hm⟩ : ∃ m, W.card = m + 4 := ⟨W.card - 4, by omega⟩
  rw [hm] at h1'
  have h1z : (2 : ℤ) * numSimplices K 1 ≤ ((m : ℤ) + 4) * (m + 3) := by
    have : m + 4 - 1 = m + 3 := by omega
    rw [this] at h1'
    exact_mod_cast h1'
  have h2z : (2 : ℤ) * numSimplices K 1 ≤ 3 * numSimplices K 2 := by exact_mod_cast h2
  have h0z : (numSimplices K 0 : ℤ) = m + 4 := by rw [h0, hm]; push_cast; ring
  refine ⟨?_, ?_⟩
  · have hq : (0 : ℤ) ≤ ((m : ℤ) + 4) ^ 2 - 7 * (m + 4) + 6 * chi K := by
      unfold chi
      rw [h0z]
      nlinarith
    have hqr : (0 : ℝ) ≤ ((m : ℝ) + 4) ^ 2 - 7 * (m + 4) + 6 * (chi K : ℝ) := by
      exact_mod_cast hq
    have hs : Real.sqrt (49 - 24 * (chi K : ℝ)) ≤ 2 * (m : ℝ) + 1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, by nlinarith⟩
    have hc : rho (chi K) ≤ m + 4 := by
      unfold rho
      apply Nat.ceil_le.mpr
      push_cast
      linarith
    rw [h0z]
    exact_mod_cast hc
  · unfold chi
    linarith

end OMA.Proof_arxiv_1907_01667

open OMA.Proof_arxiv_1907_01667 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01667.main := main_proof
