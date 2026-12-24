import OMAReductions.R_oeis_a303603_R1
-- Step oeis-a303603.R1.H1: hypothesis H1 of reduction oeis-a303603.R1
-- Credit: @muhuuh

/-!
A finite check: for each `4 ≤ n ≤ 300` a pair of distinct primes `p < q` with
`p + q = 2n`, found by a kernel-checked search on minFac.
-/

theorem OMA.solution : OMA.R_oeis_a303603_R1.H1 := by
  have h : ∀ n < 301, 4 ≤ n → ∃ p < n, 1 < p ∧ p.minFac = p ∧ (2 * n - p).minFac = 2 * n - p := by
    decide +kernel
  intro n hn h4
  obtain ⟨p, hp, h1, h2, h3⟩ := h n (by omega) h4
  exact ⟨p, _, Nat.prime_def_minFac.2 ⟨h1, h2⟩, Nat.prime_def_minFac.2 ⟨by omega, h3⟩, by omega,
    by omega⟩
