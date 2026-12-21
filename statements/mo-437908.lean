import Mathlib

/-!
# The group of quasi unitary elements of a (simple) Banach algebra
Source: https://mathoverflow.net/questions/437908

The post asks for a Banach algebra whose isometric-conjugation units are not a
deformation retract of its group of units. The example is the complex two-by-two
matrix algebra with the operator norm induced by the sup norm on ℂ². Its norm is
the maximum absolute row sum. The predicate asks that conjugation by a unit preserve
norms of all matrices, which is equivalent to being an isometry because conjugation
is linear. We negate the existence of a continuous homotopy starting at the identity,
ending in the specified subgroup, and fixing that subgroup at all times.
The post has no answer and its K-theory remark is separate.
-/

namespace OMA.S_mo_437908

open scoped Matrix.Norms.Operator

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ


def quasi (u : Matˣ) : Prop :=
  ∀ a : Mat, ‖((u⁻¹ : Matˣ) : Mat) * a * (u : Mat)‖ = ‖a‖

theorem main :
    ¬ ∃ H : unitInterval × Matˣ → Matˣ,
      Continuous H ∧
      (∀ u, H (0, u) = u) ∧
      (∀ u, quasi (H (1, u))) ∧
      (∀ t u, quasi u → H (t, u) = u) := by
  sorry

end OMA.S_mo_437908
