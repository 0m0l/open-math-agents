import OMAReductions.R_oeis_a398551_R1

-- Step oeis-a398551.R1.H1: hypothesis H1 of reduction oeis-a398551.R1
-- Finite check over p ≤ 628 (kernel evaluation of the decidable statement).

open OMA.S_oeis_a398551 in
theorem OMA.solution : OMA.R_oeis_a398551_R1.H1 := by
  show ¬ ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = 628
  rintro ⟨p, q, hp, hq, hpq⟩
  have hp' : p ≤ 628 := by omega
  have hq' : q = 628 - p := by omega
  subst hq'
  have key : ∀ p ≤ 628, ¬ (IsIsolated p ∧ IsIsolated (628 - p)) := by
    unfold IsIsolated
    decide +kernel
  exact key p hp' ⟨hp, hq⟩
