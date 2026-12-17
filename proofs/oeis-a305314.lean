import OMAStatements.S_oeis_a305314

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨?_, Nat.fib_mono (by omega), ?_⟩
  · simpa using (Nat.fib_mono (show 1 ≤ 2 * n + 1 by omega))
  · simp only [one_pow, mul_one]
    induction n with
    | zero => decide
    | succ n ih =>
      have hr (k : ℕ) : Nat.fib (k + 4) + Nat.fib k = 3 * Nat.fib (k + 2) := by
        have h₀ : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
        have h₁ : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
          @Nat.fib_add_two (k + 1)
        have h₂ : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) :=
          @Nat.fib_add_two (k + 2)
        omega
      have h := hr (2 * n + 1)
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
          show 2 * (n + 1) + 3 = 2 * n + 1 + 4 by omega]
      change Nat.fib (2 * n + 1 + 4) + Nat.fib (2 * n + 1) = 3 * Nat.fib (2 * n + 3) at h
      zify at h ih ⊢
      linear_combination ih +
        ((Nat.fib (2 * n + 1 + 4) : ℤ) - (Nat.fib (2 * n + 1) : ℤ)) * h
