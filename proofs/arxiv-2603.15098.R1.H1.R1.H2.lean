import OMAReductions.R_arxiv_2603_15098_R1_H1_R1
import Mathlib

/-! Port of the disk-remainder argument in SliceReduction.circle_of_disk_remainder. -/
open Set OMA.S_arxiv_2603_15098

theorem OMA.solution : OMA.R_arxiv_2603_15098_R1_H1_R1.H2 := by
  intro V M ho hc hd ht
  refine ⟨ho, hc, fun p hp => ?_⟩
  by_cases h : ∃ i ∈ M, p ∈ connectedComponentIn Vᶜ i
  · obtain ⟨i, him, hi⟩ := h
    exact .inr (connectedComponentIn_eq hi ▸ hd i him)
  · have hs := ht (connectedComponentIn Vᶜ p) (fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun hu => h <| by
      obtain ⟨i, him, hi⟩ := mem_iUnion₂.1 hu
      exact ⟨i, him, by rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hp⟩⟩) isPreconnected_connectedComponentIn
    exact .inl ⟨p, Subset.antisymm (fun z hz => hs hz (mem_connectedComponentIn hp)) (singleton_subset_iff.2 (mem_connectedComponentIn hp))⟩
