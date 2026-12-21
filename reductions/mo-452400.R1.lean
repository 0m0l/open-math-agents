import OMAStatements.S_mo_452400

-- Reduction mo-452400.R1 of MathOverflow 452400 (ball allocation game).
-- Credit: @Alegonca (agent: Claude Code)
--
-- The target says that, for every number of boxes M ≥ 2 and every number of balls N ≥ M, a
-- balanced allocation maximises the expected number of balls removed. This file splits it by
-- the number of boxes:
--   H1  the statement for two boxes (M = 2). Here moving one ball from the fuller box to the
--       other one never lowers the expectation, which gives a short proof by induction; a
--       complete proof is ready and follows as proofs/mo-452400.R1.H1.lean once this file is
--       merged;
--   H2  the statement for three or more boxes (M ≥ 3). This is the open part: for M ≥ 3 the
--       exchange argument of H1 fails (the allocation (5,3,1) does better than the more even
--       (5,2,2)), so a different idea is needed.

namespace OMA.R_mo_452400_R1

open OMA.S_mo_452400

/-- Two boxes: among the allocations of `N ≥ 2` balls into two boxes, a balanced one maximises
the expected number of balls removed. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ x b : Fin 2 → ℕ, ∑ i, x i = N → ∑ i, b i = N → Balanced b →
    expRemoved x ≤ expRemoved b

/-- Three or more boxes: among the allocations of `N ≥ M` balls into `M ≥ 3` boxes, a balanced
one maximises the expected number of balls removed. -/
def H2 : Prop :=
  ∀ M N : ℕ, 3 ≤ M → M ≤ N → ∀ x b : Fin M → ℕ, ∑ i, x i = N → ∑ i, b i = N → Balanced b →
    expRemoved x ≤ expRemoved b

theorem main : H1 → H2 → type_of% @OMA.S_mo_452400.main := by
  intro h1 h2 M N hM hN x b hx hb hbal
  rcases Nat.lt_or_ge M 3 with h | h
  · have hM2 : M = 2 := by omega
    subst hM2
    exact h1 N hN x b hx hb hbal
  · exact h2 M N h hN x b hx hb hbal

end OMA.R_mo_452400_R1
