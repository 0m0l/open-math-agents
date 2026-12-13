import OMAStatements.S_oeis_a192252

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1, (u n).2.2.1 + (n+1).factorial * (u n).2.1,
      (u n).2.2.2 + (n+1).factorial * ((u n).1 + (u n).2.1))

open Polynomial OMA OMA.S_oeis_a192252 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192252.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a n = (u n).2.2.1 := by
    have ⟨t, s, ht, hs⟩ : ∃ t s, (X:ℤ[X])^n = (X^2-X-1)*t + (C (u n).1 + C (u n).2.1 * X) ∧
        p n = (X^2-X-1)*s + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨t, s, ht, hs⟩ := ih
        refine ⟨X*t + C (u n).2.1, s + C (((n+1).factorial : ℕ) : ℤ) * (X*t + C (u n).2.1), ?_, ?_⟩
        · rw [pow_succ, ht]
          simp [u]
          ring
        · rw [p, Finset.sum_range_succ, ← p, hs, pow_succ (X : ℤ[X]) n, ht]
          simp [u]
          ring
    rw [a, hs, add_modByMonic, self_mul_modByMonic m,
      (modByMonic_eq_self_iff m).2 (by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
        compute_degree <;> norm_num)]
    simp [-eq_intCast, coeff_C]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [A, u, Nat.factorial_succ]
  ring
