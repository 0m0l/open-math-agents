-- Upstream: statements/mo-298883.lean (declaration OMA.S_mo_298883.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_298883
import Mathlib

open OMA.S_mo_298883

theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  refine ⟨?_, ?_⟩
  · intro A _ x d h
    have hd : d * x = x * d + 1 := by rw [← h]; abel
    have key : ∀ n : ℕ, d * x ^ (n + 1) = x ^ (n + 1) * d + ((n + 1 : ℕ) : A) * x ^ n := by
      intro n
      induction n with
      | zero => simpa using hd
      | succ n ih =>
        have e1 : ((n + 1 : ℕ) : A) * x ^ n * x = ((n + 1 : ℕ) : A) * x ^ (n + 1) := by
          rw [mul_assoc, ← pow_succ]
        calc d * x ^ (n + 1 + 1) = d * x ^ (n + 1) * x := by rw [pow_succ _ (n + 1), mul_assoc]
          _ = (x ^ (n + 1) * d + ((n + 1 : ℕ) : A) * x ^ n) * x := by rw [ih]
          _ = x ^ (n + 1) * (d * x) + ((n + 1 : ℕ) : A) * x ^ (n + 1) := by
              rw [add_mul, mul_assoc, e1]
          _ = x ^ (n + 1 + 1) * d + ((n + 1 + 1 : ℕ) : A) * x ^ (n + 1) := by
              rw [hd, mul_add, mul_one, pow_succ _ (n + 1), mul_assoc, Nat.cast_succ (n + 1)]
              noncomm_ring
    refine ⟨fun n => ?_, ?_, ?_⟩
    · rw [key n]; abel
    · show x * -d - -d * x = 1
      rw [← h]; noncomm_ring
    · simp [fourierSwap, Function.iterate_succ]
  · intro R _
    refine LinearMap.ext fun p => ?_
    simp [mulX, Polynomial.derivative_mul]
