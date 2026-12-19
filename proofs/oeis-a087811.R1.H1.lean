import OMAReductions.R_oeis_a087811_R1
-- Step oeis-a087811.R1.H1: hypothesis H1 of reduction oeis-a087811.R1
-- Credit: @muhuuh

/-!
A finite check (Oppermann up to 200): primes in `(n(n-1), n^2)` and in
`(n^2, n(n+1))` for each `2 ≤ n ≤ 200`, by a kernel-checked search on minFac.
-/

theorem OMA.solution : OMA.R_oeis_a087811_R1.H1 := by
  have h : ∀ n < 201, 1 < n → (∃ d < n, 1 < n * (n - 1) + 1 + d ∧ n * (n - 1) + 1 + d < n ^ 2 ∧
      (n * (n - 1) + 1 + d).minFac = n * (n - 1) + 1 + d) ∧ ∃ d < n, n ^ 2 + 1 + d < n * (n + 1) ∧
      (n ^ 2 + 1 + d).minFac = n ^ 2 + 1 + d := by decide +kernel
  intro n hn h1
  obtain ⟨⟨d, -, h1, h2, h3⟩, e, -, h4, h5⟩ := h n (by omega) h1
  exact ⟨⟨_, Nat.prime_def_minFac.2 ⟨h1, h3⟩, by omega, h2⟩,
    _, Nat.prime_def_minFac.2 ⟨by omega, h5⟩, by omega, h4⟩
