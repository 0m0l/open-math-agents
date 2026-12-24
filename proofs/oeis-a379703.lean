import OMAStatements.S_oeis_a379703

-- Problem: A379703 (antidiagonal sums of A343052): the conjecture a(n) = A273790((n-1)/2) for odd
-- n > 1.
-- Upstream: formal-conjectures statements/oeis-a379703.lean:0 (declaration OMA.S_oeis_a379703.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Idea: the automaton is all ON from stage 2, so A273790(j+2) = A273790(j+1) + (2j+5)^2; for odd n
-- the parity term of T vanishes, and one induction on j matches both sides.

open OMA.S_oeis_a379703

lemma OMA.full (k : ℕ) (x y : ℤ) : state (k+2) x y := by
  induction k generalizing x y with
  | zero =>
    by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
    · obtain ⟨a, b, c, d⟩ := h
      interval_cases x <;> interval_cases y <;> decide
    simp (disch := omega) only [state, decide_eq_false]; rfl
  | succ k ih => rw [state]; simp only [ih]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a379703.main := by
  rintro n hn ⟨_ | j, rfl⟩
  · omega
  rw [show (2*(j+1)+1-1)/2 = j+1 by omega, show 2*(j+1)+1 = 2*j+3 by ring, A379703,
    Finset.sum_congr rfl fun k _ => show T k _ = k*(k+1)/2 by
      rw [T, Nat.mul_eq_zero.2 (by omega : (2*j+3+1-k)%2 = 0 ∨ _), add_zero, add_comm 1]]
  clear hn
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+3 = 2*j+3+1+1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), A273790, Finset.sum_range_succ, ← A273790, ← ih]
    simp [onCount, OMA.full, Finset.card_product]
    ring_nf
    omega
