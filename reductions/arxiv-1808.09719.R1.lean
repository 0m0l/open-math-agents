import OMAStatements.S_arxiv_1808_09719

/-!
# Transcendence of the Jimm approximation limit: convergence vs. value

Reduction arxiv-1808.09719.R1. Credit: @fsoad.

For an algebraic real x of degree > 2 the target asks for a limit of the modular
approximation sequence that is transcendental. Two independent difficulties are isolated:

* H1 is convergence of the Jimm approximation sequence for such x — an analytic
  statement about the dynamics of the involution, with no arithmetic content.
* H2 is the arithmetic statement that any limit of that sequence is transcendental —
  it says nothing about whether a limit exists.

Neither hypothesis mentions the other or the target; `main` pairs a limit supplied
by H1 with the transcendence supplied by H2. This is not a conjunction split.
-/

namespace OMA.R_arxiv_1808_09719_R1

open Filter Topology

/-- The modular approximation sequence converges for algebraic x of degree > 2. -/
def H1 : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
    ∃ y : ℝ, Tendsto (OMA.S_arxiv_1808_09719.jimmApproximation x) atTop (nhds y)

/-- Any limit of that sequence is transcendental. -/
def H2 : Prop :=
  ∀ x y : ℝ, IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
    Tendsto (OMA.S_arxiv_1808_09719.jimmApproximation x) atTop (nhds y) →
    ¬ IsAlgebraic ℚ y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1808_09719.main := by
  intro hconv htrans
  intro x hx hdeg
  obtain ⟨y, hy⟩ := hconv x hx hdeg
  exact ⟨y, hy, htrans x y hx hdeg hy⟩

end OMA.R_arxiv_1808_09719_R1
