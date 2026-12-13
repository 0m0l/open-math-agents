import OMAReductions.R_oeis_a094960_R1
-- Step oeis-a094960.R1.H1: hypothesis H1 of reduction oeis-a094960.R1
-- Credit: @muhuuh

/-!
A finite check: for each `78 < k ≤ 500` a prime `3 ≤ p < 24` with
`p ≤ k % p + (k / p) % p`, found by a kernel-checked search on `minFac`.
-/

theorem OMA.solution : OMA.R_oeis_a094960_R1.H1 := by
  have h : ∀ k < 501, 78 < k → ∃ p < 24, p.minFac = p ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p := by
    decide +kernel
  intro k hk hk5
  obtain ⟨p, -, h1, h2⟩ := h k (by omega) hk
  exact ⟨p, Nat.prime_def_minFac.2 ⟨by omega, h1⟩, h2⟩
