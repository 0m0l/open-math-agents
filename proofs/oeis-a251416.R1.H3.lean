import OMAReductions.R_oeis_a251416_R1

/-!
The least positive integer missing from a prefix cannot decrease as the
prefix grows. This holds for any sequence, without using the Yellowstone rule.
-/

private theorem leastMissing_mono (f : ℕ → ℕ) :
    Monotone (fun n => sInf {p : ℕ | 0 < p ∧ ∀ i ∈ Finset.Icc 1 n, f i ≠ p}) := by
  intro m n hmn
  let S (k : ℕ) : Set ℕ := {p | 0 < p ∧ ∀ i ∈ Finset.Icc 1 k, f i ≠ p}
  change sInf (S m) ≤ sInf (S n)
  have hn : (S n).Nonempty := by
    obtain ⟨p, hp⟩ := Finset.exists_notMem (insert 0 ((Finset.Icc 1 n).image f))
    refine ⟨p, Nat.pos_of_ne_zero ?_, ?_⟩
    · intro h
      exact hp (h ▸ Finset.mem_insert_self _ _)
    · intro i hi h
      exact hp (h ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hi))
  obtain ⟨hpos, hmissing⟩ := Nat.sInf_mem hn
  apply Nat.sInf_le
  refine ⟨hpos, fun i hi => hmissing i ?_⟩
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hmn⟩

theorem OMA.solution : OMA.R_oeis_a251416_R1.H3 := by
  intro m n _ hmn
  exact leastMissing_mono OMA.S_oeis_a251416.yellowstone hmn
