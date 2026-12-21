import OMAReductions.R_oeis_a360821_R1

open Nat

/-! For `1 < n ≤ 886`, `n ≠ 7`, some `k ∈ [n, 2n)` has `k ^ 2 + 1` prime in `(n ^ 2, 2 n ^ 2)`; one `decide +kernel`
searches it, certifying primality of `1 < x < 1254 ^ 2` by coprimality with `(min (x - 1) 1253)!`. -/

def Q (x : ℕ) := 1 < x && x < 1572516 && Nat.gcd x (min (x - 1) 1253)! == 1

theorem P {x} (h : Q x) : x.Prime := by
  simp only [Q, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← coprime_iff_gcd_eq_one] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := (not_prime_iff_minFac_lt h.1.1).1 g
  have := minFac_sq_le_self (by omega) g
  have : 1253 < minFac x := by omega
  nlinarith

theorem OMA.solution : OMA.R_oeis_a360821_R1.H1 := by
  intro n a b c
  have := List.all_eq_true.1 (by decide +kernel : (List.range' 2 885).all fun n => n == 7 || (List.range' n n).any fun k => Q (k ^ 2 + 1) && n ^ 2 < k ^ 2 + 1 && k ^ 2 + 1 < 2 * n ^ 2) n (List.mem_range'_1.2 ⟨a, by omega⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨k, -, ⟨h, d⟩, e⟩ := this.resolve_left b
  exact ⟨k, P h, d, e⟩
