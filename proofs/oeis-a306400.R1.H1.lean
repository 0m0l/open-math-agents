import OMAReductions.R_oeis_a306400_R1
-- Step oeis-a306400.R1.H1: hypothesis H1 of reduction oeis-a306400.R1
-- Credit: @muhuuh

/-!
A finite check. Write `p = 6k + 5` with `k ≤ 165`. For each prime `p` an explicit prime `q`
(packed in a list) puts `p + q^2` in the middle of a twin prime pair; one kernel decide on `minFac`.
-/

abbrev Q (p : ℕ) : Prop := 2 ≤ p ∧ p.minFac = p

theorem OMA.solution : OMA.R_oeis_a306400_R1.H1 := by
  have h : ∀ k < 166, (6 * k + 5).minFac = 6 * k + 5 → ∃ q ∈ [[5,7,5,7,11,0,23,5,7,7,0,11,0,5,7,0,7,11,5,0,0,7,701,0,7,0,0,5,5,7,0,7,41,0,0,0,0,11,7,19,0,13,5,7,31,0,17,0,13,0,0,11,31,0,0,0,0,41,13,31,0,0,0,7,29,0,11,0,0,37,0,13,0,53,11,0,19,19,0,11,0,13,0,23,37,0,7,0,0,0,0,0,41,23,7,0,0,29,5,71,0,0,5,0,0,0,13,29,13,13,0,0,59,97,0,0,11,0,0,37,0,0,0,17,0,0,7,0,7,0,0,0,5,0,7,0,157,29,0,43,0,0,5,13,0,0,13,79,0,0,0,11,0,0,11,0,11,29,23,0,0,7,41,7,0,0][k]!],
      Q q ∧ Q (6 * k + 5 + q ^ 2 - 1) ∧ Q (6 * k + 5 + q ^ 2 + 1) := by
    decide +kernel
  intro p hp hpr h5
  obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  obtain ⟨q, -, h1, h2, h3⟩ := h k (by omega) hpr.minFac_eq
  exact ⟨q, Nat.prime_def_minFac.2 h1, Nat.prime_def_minFac.2 h2, Nat.prime_def_minFac.2 h3⟩
