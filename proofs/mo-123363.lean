import OMAStatements.S_mo_123363
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_123363.main := by
  intro R _ h p n
  dsimp only
  induction n with
  | zero =>
    simp [Polynomial.derivative_mul]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1), ih]
    rw [Function.iterate_succ_apply' _ (n+1) p, Function.iterate_succ_apply' _ n p]
    have e : ((n : Polynomial R) + 1) = Polynomial.C ((n:R)+1) := by simp
    have e2 : (((n+1 : ℕ) : Polynomial R) + 1) = Polynomial.C ((n:R)+1) + 1 := by simp
    rw [e, e2]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C]
    ring
