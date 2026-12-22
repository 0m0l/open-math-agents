import Mathlib.Data.Fintype.Perm

-- Problem: How rare are unholey permutations? (growth orders and zero tolerance)
-- Source: H. A. Helfgott, https://mathoverflow.net/questions/340179
-- Growth rates: Jongseo Park, https://doi.org/10.5281/zenodo.24782485
-- Formalization: @ARAand (Jongseo Park), with OpenAI Codex
-- Scope: https://github.com/lefttosolve2/open-math-agents/issues/187061
namespace OMA.S_mo_340179_growth

/-! Shift [1,n] to Fin n by subtracting one. A run ends at an element
whose successor is absent, including the last element if it belongs to S.
Helfgott takes the maximum over all subsets. Only the permutation in the
second count is required to be a single cycle. -/
namespace Helfgott

def runs {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (S.filter fun i => ∀ j ∈ S, j.val ≠ i.val + 1).card

def Admissible {n : ℕ} (k : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), runs (S.image p) ≤ runs S + k

def SingleCycle {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ∃ m : ℕ, (p ^ m) i = j

open Classical in
noncomputable def N (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) => Admissible k p).card

open Classical in
noncomputable def C (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) => Admissible k p ∧ SingleCycle p).card

/-- Pointwise two-sided growth with constants that may depend on the fixed tolerance. -/
def HasOrder (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ A B n₀ : ℕ, 0 < A ∧ 0 < B ∧
    ∀ n ≥ n₀, n ^ d ≤ A * f n ∧ f n ≤ B * n ^ d

/-- The general counting problem. The finitely many small sizes play no role. -/
def OriginalQuestion : Prop :=
  (∀ n ≥ 3, N 0 n = 2 ∧ C 0 n = 0) ∧
  ∀ k : ℕ, 0 < k → HasOrder (N k) (3*k) ∧ HasOrder (C k) (3*k-1)

end Helfgott

theorem main : Helfgott.OriginalQuestion := by
  sorry

end OMA.S_mo_340179_growth
