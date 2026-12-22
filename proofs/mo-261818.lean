import OMAStatements.S_mo_261818

open Filter Real
open scoped Topology goldenRatio

-- The iterates are ratios of successive terms of a Fibonacci recurrence.
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  let A (n : ℕ) : ℝ := (Nat.fib (n + 1) : ℝ) * x + Nat.fib n
  have hp (n : ℕ) : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have hA (n : ℕ) : 0 < A n := by dsimp [A]; positivity [hp n]
  let f := fun y : ℝ => 1 + 1 / y
  have iterate (n : ℕ) : f^[n + 1] x = A (n + 1) / A n := by
    induction n with
    | zero => simp [f, A]; field_simp
    | succ n ih =>
      rw [Function.iterate_succ_apply' f (n + 1), ih]
      have recurrence : A (n+2) = A n + A (n+1) := by
        simp only [A, Nat.fib_add_two, Nat.cast_add]; ring
      change 1 + 1 / (A (n+1) / A n) = A (n+2) / A (n+1)
      rw [recurrence]
      field_simp [(hA n).ne', (hA (n+1)).ne']; ring
  have hn := tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1)
  have hd : x + -ψ ≠ 0 := by linarith [goldenConj_neg]
  have h := ((hn.mul_const x).add_const 1).div (tendsto_fib_div_fib_succ_atTop.const_add x) hd
  rw [show (φ * x + 1) / (x + -ψ) = φ by
    apply (div_eq_iff hd).2; nlinarith [goldenRatio_mul_goldenConj]] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply h.congr fun n => ?_
  rw [iterate, ← div_div_div_cancel_right₀ (hp n).ne' (A (n+1)) (A n)]
  dsimp [A, Function.comp_def]
  congr 1 <;> field_simp [(hp n).ne']
