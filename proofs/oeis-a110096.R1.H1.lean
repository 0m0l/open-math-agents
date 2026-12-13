import OMAReductions.R_oeis_a110096_R1

-- Credit: @GearoidDC
-- The last witness from the reduction works for every shorter prefix.
open OMA.S_oeis_a110096

private theorem prefix_pos {n m k : ℕ} (hn : n ≤ m) (h : IsValid m k) :
    0 < a n := by
  classical
  have hex : ∃ j, IsValid n j := by
    refine ⟨k, h.1, ?_⟩
    intro i hi
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hi
    exact h.2 i (Finset.mem_Icc.mpr ⟨lo, hi.trans hn⟩)
  unfold a
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n _ hn
  apply prefix_pos (k := 1605) hn
  unfold IsValid
  decide +kernel
