import OMAStatements.S_mo_46444

-- Reduction mo-46444.R1 of MathOverflow 46444 (no n > 1 has exactly n groups of order n).
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by whether every group of order n is cyclic.
-- H1 (all groups of order n cyclic, e.g. n prime or gcd(n, φ(n)) = 1): any two groups of order n are
--   isomorphic, so there is exactly one isomorphism class, while HasGnu n n needs n ≥ 2 pairwise
--   non-isomorphic groups.
-- H2 (some group of order n is not cyclic): the open core.

namespace OMA.R_mo_46444_R1

open OMA.S_mo_46444

/-- The claim when every group of order `n` is cyclic. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ (H : Type) [Group H], Nat.card H = n → IsCyclic H) → ¬ HasGnu n n

/-- The claim when some group of order `n` is not cyclic. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

theorem main : H1 → H2 → type_of% @OMA.S_mo_46444.main := by
  intro h1 h2 n hn
  by_cases h : ∀ (H : Type) [Group H], Nat.card H = n → IsCyclic H
  · exact h1 n hn h
  · apply h2 n hn
    push_neg at h
    obtain ⟨H, hH, hc, hnc⟩ := h
    exact ⟨H, hH, hc, hnc⟩

end OMA.R_mo_46444_R1
