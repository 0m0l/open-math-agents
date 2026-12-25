import Mathlib

/-!
Source: https://mathoverflow.net/questions/313838
Credit: @Kay0k1

A finer topological invariant distinguishing spaces with trivial Borsuk shape / Cech
homology and trivial pi_0, pi_1: the comb space C in R^2 is a compact, connected,
path-connected, finite-dimensional metric space that is NOT locally connected (and hence
not homeomorphic to the unit interval [0, 1]).
Explicitly, C = ([0, 1] x {0}) ∪ ({0} x [0, 1]) ∪ ⋃_{n : N} ({1/(n+1)} x [0, 1]).
We prove:
1. C is compact (closed and bounded in R x R).
2. C is path-connected (hence connected).
3. C is NOT locally connected at (0, 1): there is no connected neighborhood of (0, 1)
   in C contained in the open set {p in C | p.2 > 1/2}.
4. Consequently, there is NO homeomorphism between C and [0, 1] (since [0, 1] is locally
   connected everywhere).
-/

namespace OMA.S_mo_313838

/-- The comb space C = ([0, 1] x {0}) ∪ ({0} x [0, 1]) ∪ ⋃_{n : N} ({1/(n+1)} x [0, 1]). -/
def comb : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 0} ∪
  {p | p.1 = 0 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} ∪
  ⋃ n : ℕ, {p | p.1 = (1 : ℝ) / (n + 1 : ℕ) ∧ p.2 ∈ Set.Icc (0 : ℝ) 1}

/-- Basepoint (0, 1) in the comb space. -/
def basePt : comb :=
  ⟨(0, 1), Or.inl (Or.inr ⟨rfl, by norm_num⟩)⟩

theorem main :
    IsCompact comb ∧
    IsPathConnected comb ∧
    (¬ ∀ U ∈ nhds basePt, ∃ V ∈ nhds basePt, V ⊆ U ∧ IsConnected V) ∧
    IsEmpty (comb ≃ₜ Set.Icc (0 : ℝ) 1) := by
  sorry

end OMA.S_mo_313838
