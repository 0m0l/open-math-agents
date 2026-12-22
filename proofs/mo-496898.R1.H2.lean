import OMAReductions.R_mo_496898_R1

-- Step mo-496898.R1.H2: hypothesis H2 of reduction mo-496898.R1
-- Credit: @EN1AK
-- H2 := ∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ n : ℕ, (n+2).factorial % p ≠ c.val

/-- The counting argument below was posted by @Cameron-Lyons in step note #1058250. -/
theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  let residue (n : ℕ) := (n + 2).factorial % p
  let early := (Finset.range (p - 2)).image residue
  have early_bound : early.card ≤ p - 2 :=
    Finset.card_range (p - 2) ▸ Finset.card_image_le
  have hcard : (insert 0 early).card < (Finset.range p).card := by
    rw [Finset.card_range]
    have := Finset.card_insert_le 0 early
    have := hp.two_le
    omega
  obtain ⟨c, hc, omitted⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨c, Finset.mem_range.mp hc⟩, ?_⟩
  intro n h
  apply omitted
  change residue n = c at h
  rw [← h]
  by_cases hn : n + 2 < p
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  · have hd := Nat.dvd_factorial hp.pos (show p ≤ n + 2 by omega)
    simp [residue, Nat.mod_eq_zero_of_dvd hd]

