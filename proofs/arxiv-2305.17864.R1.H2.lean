import OMAReductions.R_arxiv_2305_17864_R1
import Mathlib

-- Step arxiv-2305.17864.R1.H2: A counterexample by direct evaluation: for k = 1 and n = 14 the quartic invariant is not positive.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_arxiv_2305_17864_R1.H2 := by
  show ¬ OMA.S_arxiv_2305_17864.Conjecture61
  intro h
  have h1 : (0 : ℤ) < OMA.S_arxiv_2305_17864.quarticInvariant 1 14 := h 1 14 (Or.inl rfl) (by decide)
  have h2 : OMA.S_arxiv_2305_17864.quarticInvariant 1 14 ≤ 0 := by decide +kernel
  omega
