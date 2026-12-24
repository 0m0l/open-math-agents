import FormalConjectures.Wikipedia.EulerBrick

/-!
# Reduction of the 4-dimensional Euler brick question to the all-dimensions form
Credit: @

`n_dim_euler_brick_existence` asks for an Euler hyperbrick in every dimension `n > 3`.
The 4-dimensional question `four_dim_euler_brick_existence` is its `n = 4` instance, so the
all-dimensions statement is strictly stronger.

`H1` is the all-dimensions form, `H2` its instantiation at `n = 4`.  Proving `H1` closes the
problem; `H2` is one application of `H1` to `n = 4`.
-/

open EulerBrick

namespace OMA.R_EulerBrick_four_dim_euler_brick_existence_R1

/-- The stronger statement: an Euler hyperbrick exists in every dimension `n > 3`. -/
def H1 : Prop :=
  ∀ n > 3, ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

/-- The `n = 4` instance follows from the all-dimensions statement. -/
def H2 : Prop :=
  (∀ n > 3, ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides) →
    ∃ sides : Fin 4 → ℕ+, IsEulerHyperBrick 4 sides

theorem main : H1 → H2 → type_of% @EulerBrick.four_dim_euler_brick_existence := by
  intro h1 h2
  exact h2 h1

end OMA.R_EulerBrick_four_dim_euler_brick_existence_R1
