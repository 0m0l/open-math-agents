import OMAStatements.S_oeis_a103995

open Finset

-- Problem: A103995: First column of triangle A103910.
-- Upstream: formal-conjectures statements/oeis-a103995.lean:0 (declaration OMA.S_oeis_a103995.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: row n-1 >= 1 of F*T = I in column 0 reads
-- Sum_{k=0..n-2} F(n-1,k)*T(k,0) + F(n-1,n-1)*T(n-1,0) = 0, and F(n-1,n-1) = 1
-- because P(n-1) is a product of positive Fibonacci numbers. Shifting the index of the sum
-- (i = k+1) gives the recurrence.

namespace R10A103995

open OMA.S_oeis_a103995

theorem fibFact_zero : fibFact 0 = 1 := by
  simp [fibFact]

theorem fibFact_ne (n : ℕ) : fibFact n ≠ 0 := by
  rw [fibFact, prod_ne_zero_iff]
  intro j hj
  exact_mod_cast (Nat.fib_pos.mpr (mem_Icc.mp hj).1).ne'

theorem fib_diag (n : ℕ) : fibonomial n n = 1 := by
  simp [fibonomial, fibFact_zero, fibFact_ne]

theorem bridge (g : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ Icc 1 m, g (i - 1) = ∑ k ∈ range m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, Nat.add_sub_cancel]

theorem key (T : ℕ → ℕ → ℚ)
    (hright : ∀ n m : ℕ, ∑ k ∈ range (n + 1), fibonomial n k * T k m =
      if n = m then 1 else 0) (m : ℕ) :
    T (m + 1) 0 = -∑ i ∈ Icc 1 (m + 1), T (i - 1) 0 * fibonomial (m + 1) (i - 1) := by
  have h := hright (m + 1) 0
  rw [sum_range_succ, if_neg (by omega), fib_diag, one_mul] at h
  rw [bridge (fun k => T k 0 * fibonomial (m + 1) k) (m + 1), sum_congr rfl (fun k _ => mul_comm (T _ 0) _)]
  linarith

end R10A103995

open OMA.S_oeis_a103995 R10A103995 in
theorem OMA.solution : type_of% @OMA.S_oeis_a103995.main := by
  intro T _hlow hright _hleft n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  unfold a
  exact key T hright m

