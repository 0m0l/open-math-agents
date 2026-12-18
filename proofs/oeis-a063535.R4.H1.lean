import OMAReductions.R_oeis_a063535_R4
import Mathlib

-- Step oeis-a063535.R4.H1: hypothesis H1 of reduction oeis-a063535.R4
-- Credit: @58trgrgy2s-oss (adaptation); original argument from proofs/oeis-a063535.R2.H1.lean on main
-- Reused by lts-wiki: OMA.R_oeis_a063535_R4.H1 states the same proposition as OMA.R_oeis_a063535_R2.H1,
-- solved in proofs/oeis-a063535.R2.H1.lean (LTS 817e4cf).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/817e4cf54909165f77b492fc0a0395074b9eb294/proofs/oeis-a063535.R2.H1.lean (via LTS Wiki)
-- Idea: p(k+1)^2 < p(k) p(k+2) together with AM-GM gives 2 p(k+1) < p(k) + p(k+2).

theorem OMA.solution : OMA.R_oeis_a063535_R4.H1 := by
  rintro q ⟨k, hq, h⟩
  refine ⟨k, hq, ?_⟩
  have h' : ((Nat.nth Nat.Prime (k + 1) : ℕ) : ℤ) ^ 2 <
      ((Nat.nth Nat.Prime k : ℕ) : ℤ) * ((Nat.nth Nat.Prime (k + 2) : ℕ) : ℤ) := by
    exact_mod_cast h
  nlinarith [sq_nonneg (((Nat.nth Nat.Prime k : ℕ) : ℤ) - ((Nat.nth Nat.Prime (k + 2) : ℕ) : ℤ))]
