import OMAReductions.R_oeis_a090688_R1
-- Step oeis-a090688.R1.H1: hypothesis H1 of reduction oeis-a090688.R1
-- Credit: @muhuuh

/-!
A finite check: for each `1 ≤ k ≤ 400` that is not a square above 2, an `x ≥ 1`
with `k * x ^ 2 - 1` prime, found by a kernel-checked search on `minFac`.
-/

theorem OMA.solution : OMA.R_oeis_a090688_R1.H1 := by
  have h : ∀ k < 401, 0 < k → ¬ (2 < k ∧ IsSquare k) → ∃ x < 63, 1 ≤ x ∧ 2 ≤ k * x ^ 2 - 1 ∧
      (k * x ^ 2 - 1).minFac = k * x ^ 2 - 1 := by
    decide +kernel
  intro k hk h1 hns
  obtain ⟨x, -, h1, h2⟩ := h k (by omega) h1 hns
  exact ⟨x, h1, Nat.prime_def_minFac.2 h2⟩
