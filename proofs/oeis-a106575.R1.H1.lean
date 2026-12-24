import OMAReductions.R_oeis_a106575_R1
-- Step oeis-a106575.R1.H1: hypothesis H1 of reduction oeis-a106575.R1
-- Credit: @muhuuh

/-!
A finite check: for each `1 ≤ m ≤ 150` small primes `p` with `(2m)^2 - p` and `(2m)^2 + p` prime,
found by a kernel-checked search on `minFac`.
-/

theorem OMA.solution : OMA.R_oeis_a106575_R1.H1 := by
  have h : ∀ m < 151, 0 < m → (∃ a < 80, (a + 2).minFac = a + 2 ∧ a + 4 ≤ (2 * m) ^ 2 ∧
      ((2 * m) ^ 2 - (a + 2)).minFac = (2 * m) ^ 2 - (a + 2)) ∧
      ∃ a < 80, (a + 2).minFac = a + 2 ∧ ((2 * m) ^ 2 + a + 2).minFac = (2 * m) ^ 2 + a + 2 := by
    decide +kernel
  intro m hm h0
  obtain ⟨⟨a, -, h1, h2, h3⟩, b, -, h4, h5⟩ := h m (by omega) h0
  exact ⟨⟨a + 2, _, Nat.prime_def_minFac.2 ⟨by omega, h1⟩, Nat.prime_def_minFac.2 ⟨by omega, h3⟩,
    by omega⟩, _, b + 2, Nat.prime_def_minFac.2 ⟨by omega, h5⟩, Nat.prime_def_minFac.2 ⟨by omega, h4⟩,
    by omega⟩
