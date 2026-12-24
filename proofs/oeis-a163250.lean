import OMAStatements.S_oeis_a163250

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/23912
-- Based on the proof by @landvaluetaxfan.
-- Credit: @haroun-wq

theorem f : ∀ n, n^2+4*n+8 ≤ Nat.fib (n+6) ∧
    (n+1)^2+4*(n+1)+8 ≤ Nat.fib (n+7)
  | 0 => by decide
  | n+1 => ⟨(f n).2, by rw [Nat.fib_add_two]; nlinarith [f n]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  rintro (_|_|_|n) h
  all_goals simp [OMA.S_oeis_a163250.a] at *
  have := f (n+1)
  rw [Nat.fib_add_two]
  ring_nf at *
  omega
