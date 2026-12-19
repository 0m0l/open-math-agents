import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1

/-! A peeling reduction for four-color transversal incidences. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Peeling low-degree vertices from a dense incidence family leaves a nonempty core. -/
def H1 : Prop :=
  ∀ {P E : Type} [DecidableEq P] [DecidableEq E]
    (V : Finset P) (F : Finset E) (row : E → Finset P) (s n : ℕ),
    0 < n → V.card ≤ n → (∀ e ∈ F, (row e).Nonempty ∧ row e ⊆ V) →
    n ^ 2 ≤ 4 * s * F.card →
    ∃ U ⊆ V, ∃ G ⊆ F, U.Nonempty ∧ (∀ e ∈ G, row e ⊆ U) ∧
      ∀ p ∈ U, n < 8 * s * (G.filter (fun e => p ∈ row e)).card

/-- A nonempty witnessed transversal system has a point of low line degree. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ,
    ∀ T B V : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → V ⊆ T \ B → 2 * (T \ B).card ≤ B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
      ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
        (∀ p ∈ V, (W p).card = 2 ∧ ∀ K ∈ W p, p ∈ K ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b]) →
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
        ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (V.filter (fun p => p ∈ L)).card = 4) →
          ∀ color : ℝ² → Fin 4,
          (∀ L ∈ F, ∀ i : Fin 4,
            (V.filter (fun p => p ∈ L ∧ color p = i)).card = 1) →
          V.Nonempty → ∃ p ∈ V,
        8 * s * (F.filter (fun L => p ∈ L)).card ≤ T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1.H2 := by
  classical
  intro peel low s C hs
  obtain ⟨N, bound⟩ := low s C hs
  refine ⟨N + 1, ?_⟩
  intro T B V hN hnc hB hV hlo hhi W hw hd F hf color hc
  by_contra! dense
  let row := fun L : AffineSubspace ℝ ℝ² => V.filter (fun p => p ∈ L)
  have hVT : V ⊆ T := fun p hp => (Finset.mem_sdiff.mp (hV hp)).1
  obtain ⟨U, hU, G, hG, hne, hclosed, hdeg⟩ :=
    peel V F row s T.card (by omega) (Finset.card_le_card hVT) (by
      intro e he
      refine ⟨Finset.card_pos.mp ?_, Finset.filter_subset _ _⟩
      change 0 < (V.filter (fun p => p ∈ e)).card
      rw [(hf e he).2]
      decide) dense
  have hrow (L) (hL : L ∈ G) : U.filter (fun p => p ∈ L) = row L := by
    ext p
    simp only [row, Finset.mem_filter]
    exact ⟨fun h => ⟨hU h.1, h.2⟩, fun h => ⟨hclosed L hL (Finset.mem_filter.mpr h), h.2⟩⟩
  obtain ⟨p, hp, hsmall⟩ := bound T B U (by omega) hnc hB
    (fun p hp => hV (hU hp)) hlo hhi W (fun p hp => hw p (hU hp))
    (fun p hp q hq => hd p (hU hp) q (hU hq)) G (by
      intro L hL
      exact ⟨(hf L (hG hL)).1, (congrArg Finset.card (hrow L hL)).trans (hf L (hG hL)).2⟩)
    color (by
      intro L hL i
      have eq := congrArg (fun A : Finset ℝ² => (A.filter (fun p => color p = i)).card) (hrow L hL)
      simpa only [row, Finset.filter_filter] using eq.trans (by
        simpa only [row, Finset.filter_filter] using hc L (hG hL) i)) hne
  have hlarge := hdeg p hp
  exact (Nat.not_lt_of_ge hsmall) (by
    simpa only [row, Finset.mem_filter, hU hp, true_and] using hlarge)

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2
