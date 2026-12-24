import OMAStatements.S_oeis_a193665

-- Problem: A193665, the recurrence a(n) + (-n-4) a(n-1) + (n+1) a(n-2) - a(n-3) = 0 for
-- a(n) = Sum_{k=0..n} (k+1)(n+1) r(n-k).
-- Upstream: formal-conjectures statements/oeis-a193665.lean (declaration OMA.S_oeis_a193665.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Status: proved here (the stated recurrence holds for n >= 3).
-- Proof: r(k+1) = a(k) = (k+1) Sum_{i<=k} (i+1) r(k-i); rewriting with these and peeling the low
-- terms off every sum leaves a ring identity in a few common sums.

open OMA.S_oeis_a193665 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a193665.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hr (k : ℕ) : r (k + 1) = a k := by rw [r, a, sum_range]
  have ha (k : ℕ) : a k = (k + 1) * ∑ i ∈ range (k + 1), ((i : ℤ) + 1) * r (k - i) := by
    rw [a, mul_sum]; congr 1; ext; ring
  simp [ha, hr, sum_range_succ', add_mul, sum_add_distrib]
  ring
