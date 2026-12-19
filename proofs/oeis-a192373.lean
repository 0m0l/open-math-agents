import OMAStatements.S_oeis_a192373

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n+1 => ((u n).2.1 + (u n).2.2.2 + 4*(u n).2.2.1,
      (u n).1 + (u n).2.1 + (u n).2.2.1 + 5*(u n).2.2.2,
      (u n).1 + (u n).2.2.2, (u n).2.1 + (u n).2.2.1 + (u n).2.2.2)

open Polynomial OMA OMA.S_oeis_a192373 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192373.main := by
  have A (n : ℕ) : a n = (u n).2.2.1 := by
    have ⟨s, t, hs, ht⟩ : ∃ s t, (pq n).1 = C (u n).2.1 * X + C (u n).1 + (X^2-X-1)*s ∧
        (pq n).2 = C (u n).2.2.2 * X + C (u n).2.2.1 + (X^2-X-1)*t := by
      induction n with
      | zero => exact ⟨0, 0, by simp [pq, u]⟩
      | succ n ih =>
        obtain ⟨s, t, hs, ht⟩ := ih
        exact ⟨X*s + C (u n).2.1 + (X+4)*t + C (u n).2.2.2, s + X*t + C (u n).2.2.2,
          by simp [pq, u, hs, ht]; ring, by simp [pq, u, hs, ht]; ring⟩
    rw [a, p,
      (div_modByMonic_unique t _ (by monicity!) ⟨ht.symm,
        degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [A, u]
  ring
