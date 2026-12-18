import OMAStatements.S_mo_215792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hfr x hx t ht
  have hs : IsClosed {u : ℝ | φ u x ∈ N} := hN.preimage (hcont x)
  have key := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := 0) (b := t)
    (hs.inter isClosed_Icc) (by simp only [Set.mem_ofPred_eq, h0]; exact hInit hx) ?_
  · exact key ⟨ht, le_rfl⟩
  · rintro u ⟨hu, hu0, hut⟩
    simp only [Set.mem_ofPred_eq] at hu
    by_cases hi : φ u x ∈ interior N
    · apply mem_nhdsWithin_of_mem_nhds
      apply Filter.mem_of_superset ((isOpen_interior.preimage (hcont x)).mem_nhds hi)
      intro v hv
      show φ v x ∈ N
      exact interior_subset (s := N) hv
    · have hf : φ u x ∈ frontier N := by
        rw [hN.frontier_eq]; exact ⟨hu, hi⟩
      obtain ⟨δ, hδ, hδs⟩ := hfr x hx u hu0 hf
      apply Filter.mem_of_superset (Ioo_mem_nhdsGT (show u < u + δ by linarith))
      intro v hv
      have h1 := hδs (v - u) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [← hadd] at h1
      simp only [Set.mem_ofPred_eq]
      convert h1 using 2
      ring
