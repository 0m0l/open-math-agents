import OMAStatements.S_oeis_a163250

theorem f : ∀ n, n ^ 2 + 4 * n + 8 ≤ Nat.fib (n + 6) ∧ (n + 1) ^ 2 + 4 * (n + 1) + 8 ≤ Nat.fib (n + 7)
  | 0 => by decide
  | n + 1 => ⟨(f n).2, by rw [Nat.fib_add_two (n := n + 6)]; nlinarith [f n]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  rintro (_ | _ | _ | m) h
  all_goals simp [OMA.S_oeis_a163250.a] at *
  have := f m; have := f (m + 1)
  rw [Nat.fib_add_two (n := m + 7)]
  ring_nf at *
  omega
