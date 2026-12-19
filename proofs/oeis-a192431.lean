import OMAStatements.S_oeis_a192431

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n+1 => ((u n).2.1 + (u n).2.2.2 + 2*(u n).2.2.1,
      (u n).1 + (u n).2.1 + (u n).2.2.1 + 3*(u n).2.2.2,
      (u n).1 + (u n).2.2.2, (u n).2.1 + (u n).2.2.1 + (u n).2.2.2)

open Polynomial OMA OMA.S_oeis_a192431 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192431.main := by
  have A (n : ℕ) : a n = (u n).2.1 + (u n).2.2.2 := by
    have ⟨s, t, hs, ht⟩ : ∃ s t, (pq n).1 = C (u n).2.1 * X + C (u n).1 + (X^2-X-1)*s ∧
        (pq n).2 = C (u n).2.2.2 * X + C (u n).2.2.1 + (X^2-X-1)*t := by
      induction n with
      | zero => exact ⟨0, 0, by simp [pq, u]⟩
      | succ n ih =>
        obtain ⟨s, t, hs, ht⟩ := ih
        exact ⟨X*s + C (u n).2.1 + (X+2)*t + C (u n).2.2.2, s + X*t + C (u n).2.2.2,
          by simp [pq, u, hs, ht]; ring, by simp [pq, u, hs, ht]; ring⟩
    rw [a, p,
      (div_modByMonic_unique (s+t)
        (C ((u n).2.1 + (u n).2.2.2) * X + C ((u n).1 + (u n).2.2.1)) (by monicity!)
        ⟨by rw [hs, ht]; simp; ring,
          degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast, coeff_C]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [A, u]
  ring
