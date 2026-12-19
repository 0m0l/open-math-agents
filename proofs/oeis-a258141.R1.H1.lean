import OMAReductions.R_oeis_a258141_R1
-- Step oeis-a258141.R1.H1: hypothesis H1 of reduction oeis-a258141.R1
-- Credit: @muhuuh

/-!
A finite check: for each `1 ≤ n ≤ 250` some `r ≤ 5` and primes `p, q` with `2p + 3`
prime and `n + r = p ^ 2 + q`, found by a kernel-checked search on minFac.
-/

theorem OMA.solution : OMA.R_oeis_a258141_R1.H1 := by
  have h : ∀ n < 251, 0 < n → ∃ r < 6, ∃ p < 14, 1 < p ∧ p.minFac = p ∧
      (2 * p + 3).minFac = 2 * p + 3 ∧ p ^ 2 + 1 < n + r ∧
      (n + r - p ^ 2).minFac = n + r - p ^ 2 := by decide +kernel
  intro n hn h0
  obtain ⟨r, hr, p, -, h1, h2, h3, h4, h5⟩ := h n (by omega) h0
  exact ⟨r, by omega, p, _, Nat.prime_def_minFac.2 ⟨h1, h2⟩, Nat.prime_def_minFac.2 ⟨by omega, h5⟩,
    Nat.prime_def_minFac.2 ⟨by omega, h3⟩, by omega⟩
