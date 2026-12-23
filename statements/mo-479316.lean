import Mathlib

/-!
# Sharp tidal form factor for separated equal-volume regions

MathOverflow question 479316 by jacktang1996
https://mathoverflow.net/questions/479316

We state the sharp supremum 2π from the resolution linked in the post
(https://arxiv.org/abs/2411.12631). This answers both the finiteness question
and the comparison with 10π/3.

The bodies are open connected regions in Euclidean three-space, of equal
positive finite Lebesgue volume. Separation means a positive lower bound
on their mutual distance. The directional kernel is the Hessian of
the Newtonian potential kernel 1/‖z‖ applied twice to a direction.
Separation bounds the kernel on the product of the two regions, and
finite volume makes the displayed integrals genuine integrals.

The matrix 2-norm of a real symmetric Hessian is the supremum of the
absolute directional quadratic form over unit vectors. Taking the least
upper bound over all pairs of regions and unit directions expresses the
same sharp bound and permits approximation by admissible regions.
-/

namespace OMA.S_mo_479316

open MeasureTheory
open scoped ENNReal InnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def Admissible (A B : Set Space) : Prop :=
  IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
    0 < volume A ∧ volume A < ∞ ∧ volume A = volume B ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y

noncomputable def directionalKernel (z v : Space) : ℝ :=
  (3 * ⟪z, v⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ‖v‖ ^ 2) / ‖z‖ ^ 5

noncomputable def averagedHessian (A B : Set Space) (v : Space) : ℝ :=
  (∫ x in A, ∫ y in B, directionalKernel (x - y) v) / (volume A).toReal

def formFactors : Set ℝ :=
  {k | ∃ A B : Set Space, Admissible A B ∧
    ∃ v : Space, ‖v‖ = 1 ∧ k = |averagedHessian A B v|}

theorem main : IsLUB formFactors (2 * Real.pi) := by
  sorry

end OMA.S_mo_479316
