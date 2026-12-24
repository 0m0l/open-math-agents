import OMAStatements.S_oeis_a331377

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a331377.lean#L5-L11 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a331377.lean#L13-L19 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a331377.lean#L21-L26 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a331377.lean#L30-L41 (via LTS Wiki)
-- OEIS A331377. Statement credit: @sobrien032.
-- Use the previous proof's checkerboard parity invariant. For three odd
-- primes, the coordinates of each edge agree modulo two. Multiplying
-- these congruences in opposite orders shows the determinant is even.
open OMA.S_oeis_a331377

theorem OMA.solution : type_of% @OMA.S_oeis_a331377.main := by
  intro _ n hn
  by_cases h : n = 1
  · subst n
    exact ⟨1, by norm_num [a, prime, show spiral 2 = (1, 0) from rfl,
      show spiral 3 = (1, 1) from rfl, show spiral 5 = (-1, 1) from rfl, triangleArea]⟩
  have walkParity (k : ℕ) : ((walk k).1 + (walk k).2 - k) % 2 = 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have : ((direction (runState k).1).1 + (direction (runState k).1).2) % 2 = 1 := by
        unfold direction
        split <;> decide
      simp only [walk, Prod.fst_add, Prod.snd_add]
      push_cast
      omega
  have parity (j : ℕ) (hj : 1 < j) : (spiral (prime j)).1 ≡ (spiral (prime j)).2 [ZMOD 2] := by
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < j - 1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at this
    have := (Nat.prime_nth_prime _).eq_two_or_odd.resolve_left this.ne'
    have := walkParity (Nat.nth Nat.Prime (j - 1) - 1)
    unfold Int.ModEq spiral prime
    omega
  have mid := parity (n + 1) (by omega)
  have v := (parity n (by omega)).sub mid
  have w := (parity (n + 2) (by omega)).sub mid
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (v.symm.mul w)
  exact ⟨|k|, by simp only [a, triangleArea, Prod.fst_sub, Prod.snd_sub]; rw [hk]; simp [abs_mul]⟩
