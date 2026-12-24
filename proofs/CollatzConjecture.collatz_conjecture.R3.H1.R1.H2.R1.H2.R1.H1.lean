import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1_H2_R1

open CollatzConjecture

private lemma halve (m : ℕ) : collatzStep (2*m) = m := by
  unfold collatzStep
  rw [if_pos (by rw [Nat.even_iff]; omega)]
  omega

private lemma oddPair (m : ℕ) : collatzStep (collatzStep (2*m+1)) = 3*m+2 := by
  have first : collatzStep (2*m+1) = 2*(3*m+2) := by
    unfold collatzStep
    rw [if_neg (by rw [Nat.even_iff]; omega)]
    ring
  rw [first, halve]

/-- Each halving consumes one factor of two in the slope. The intercept
alone determines whether it must be preceded by an odd step, so we can
choose the same time for the whole progression. -/
private theorem uniformTime (b a c : ℕ) (ha : Odd a) :
    ∃ A C t : ℕ, Odd A ∧ t ≤ 2*b ∧
      ∀ k : ℕ, collatzStep^[t] (a*(2^b*k)+c) = A*k+C := by
  induction b generalizing a c with
  | zero => exact ⟨a, c, 0, ha, le_rfl, by simp⟩
  | succ b ih =>
    rcases Nat.even_or_odd c with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨A, C, t, hA, ht, h⟩ := ih a q ha
      refine ⟨A, C, t+1, hA, by omega, fun k => ?_⟩
      rw [Function.iterate_succ_apply,
        show a*(2^(b+1)*k)+(q+q) = 2*(a*(2^b*k)+q) by ring, halve, h]
    · obtain ⟨A, C, t, hA, ht, h⟩ := ih (3*a) (3*q+2) ((show Odd 3 by decide).mul ha)
      refine ⟨A, C, t+2, hA, by omega, fun k => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show a*(2^(b+1)*k)+(2*q+1) = 2*(a*(2^b*k)+q)+1 by ring, oddPair,
        show 3*(a*(2^b*k)+q)+2 = 3*a*(2^b*k)+(3*q+2) by ring, h]

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro b a c ha
  obtain ⟨A, C, t, hA, _, h⟩ := uniformTime b a c ha
  exact ⟨A, C, hA, fun k => ⟨t, h k⟩⟩
