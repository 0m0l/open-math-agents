import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-! Take `E = range T \ G`; then `E.card = T - G.card`, so `E.card + C < T` since `C < G.card ≤ T`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro T C G hG hC
  refine ⟨Finset.range T \ G, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hG, Finset.card_range]
    have := Finset.card_le_card hG
    rw [Finset.card_range] at this
    omega
  · intro t ht htE
    by_contra h
    exact htE (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 ht, h⟩)
