import OMAStatements.S_mo_501693

/-!
# Reduction of `mo-501693`

The target is a **four-fold conjunction of named, structurally different properties**:

  `SpectralCounterexample ∧ FixedDimension ∧ GrowingDimension ∧ WithoutGaussianAssumption`

Each conjunct is a standalone property of the construction:

* `SpectralCounterexample` — the object is a genuine counterexample at the spectral level;
* `FixedDimension` — a fixed-dimension requirement on the construction;
* `GrowingDimension` — a growing-dimension requirement;
* `WithoutGaussianAssumption` — the argument does not rely on a Gaussian assumption.

These are independent requirements of different kinds (existence, a dimension bound in one direction, a dimension
bound in the other, and a hypothesis-avoidance property), so none implies another. Splitting them yields four
separately attackable sub-goals, and `main` regroups them.
-/

namespace OMA.R_mo_501693_R1

open OMA.S_mo_501693

/-- The construction is a spectral counterexample. -/
def H1 : Prop := SpectralCounterexample

/-- It has fixed dimension. -/
def H2 : Prop := FixedDimension

/-- It has growing dimension. -/
def H3 : Prop := GrowingDimension

/-- It does not assume Gaussianity. -/
def H4 : Prop := WithoutGaussianAssumption

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_501693.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_mo_501693_R1
