import OMAReductions.R_Erdos78_erdos_78_R2
import Mathlib

-- Adapted from the filed-early proof in PR 114676 by IgorReszczynski (Apache-2.0).

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2.H1 := by
  classical
  intro n k G h s hs
  have hcard : s.card = 2 * k := hs.card_eq
  obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq (show k ≤ s.card by omega)
  have hBc : (s \ A).card = k := by
    rw [Finset.card_sdiff_of_subset hAs]; omega
  obtain ⟨x, hx, y, hy, hn⟩ := h A (s \ A) hAc hBc Finset.disjoint_sdiff
  have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  have hne : x ≠ y := fun e => hyA (e ▸ hx)
  exact hn (hs.isClique (Finset.mem_coe.mpr (hAs hx))
    (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hy).1) hne)
