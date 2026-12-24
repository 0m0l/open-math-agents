import OMAReductions.R_oeis_a242483_R1

-- Step oeis-a242483.R1.H1: hypothesis H1 of reduction oeis-a242483.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1 ≤ n → v n ≤ 2
-- Each of the three residues is < n, so their sum is < 3 n and the quotient is ≤ 2.

theorem OMA.solution : OMA.R_oeis_a242483_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a242483.v
  have h1 := Nat.mod_lt (n * (n + 1) / 2) (show 0 < n by omega)
  have h2 := Nat.mod_lt (OMA.S_oeis_a242483.sigma n) (show 0 < n by omega)
  have h3 := Nat.mod_lt (OMA.S_oeis_a242483.antisigma n) (show 0 < n by omega)
  have hlt : (n * (n + 1) / 2) % n + OMA.S_oeis_a242483.sigma n % n
      + OMA.S_oeis_a242483.antisigma n % n < 3 * n := by omega
  have := (Nat.div_lt_iff_lt_mul (show 0 < n by omega)).2 (by simpa [Nat.mul_comm] using hlt)
  omega
