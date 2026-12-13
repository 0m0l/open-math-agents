import OMAReductions.R_oeis_a246452_R1
-- Step oeis-a246452.R1.H1: hypothesis H1 of reduction oeis-a246452.R1
-- Credit: @muhuuh

/-!
A finite check: for every `1 < m ≤ 400` with `m ^ 2 + 1` prime, a split `m = a + b` with `a ≤ b` and
`a ^ 2 + 1`, `b ^ 2 + 1` prime is found by a kernel-checked search on `minFac`.
-/

theorem OMA.solution : OMA.R_oeis_a246452_R1.H1 := by
  have h : ∀ m < 401, 1 < m → (m ^ 2 + 1).minFac = m ^ 2 + 1 → ∃ a < m, a + 1 ≤ m - (a + 1) ∧
      ((a + 1) ^ 2 + 1).minFac = (a + 1) ^ 2 + 1 ∧
      ((m - (a + 1)) ^ 2 + 1).minFac = (m - (a + 1)) ^ 2 + 1 := by decide +kernel
  intro m hm hA h1
  obtain ⟨a, -, h2, h3, h4⟩ := h m (by omega) h1 hA.minFac_eq
  exact ⟨a + 1, _, Nat.prime_def_minFac.2 ⟨by nlinarith, h3⟩, Nat.prime_def_minFac.2 ⟨by nlinarith, h4⟩,
    h2, by omega⟩
