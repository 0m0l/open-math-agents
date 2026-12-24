import Mathlib

/-!
# K⟨x, y⟩ / ⟨x², xy + y²⟩ is a 6-dimensional algebra with an admissible ideal

Source: https://mathoverflow.net/questions/452806, question body. The asker classifies the
noncommutative polynomials f for which A_f = K⟨x, y⟩ / ⟨x², f⟩ is finite dimensional and the
ideal I_f = ⟨x², f⟩ is admissible (J^n ⊆ I_f ⊆ J² for some n ≥ 2, where J = ⟨x, y⟩), and gives as
an example that f = xy + y² works and gives a 6-dimensional algebra. That example is stated
here, for every field K.

Conventions: K⟨x, y⟩ is FreeAlgebra K (Fin 2) with x = ι 0 and y = ι 1; A_f is the quotient
RingQuot by the relation identifying x² and xy + y² with 0 (the quotient by the two-sided ideal
they generate). The three parts are: A_f is finite dimensional over K, its dimension is 6, and
every monomial of length 4 in x, y maps to 0 in A_f, i.e. J^4 ⊆ I_f (J^4 is the two-sided ideal
spanned by the words of length at least 4). The other inclusion I_f ⊆ J² holds because both
generators are homogeneous of degree 2, and is not restated.

Credit: @yhay81

Not stated: the classification question itself, and the question's other two examples
(f = xy + yx + y² giving an infinite-dimensional algebra, f = yx + xy² + y³ a non-admissible one).
-/

namespace OMA.S_mo_452806

/-- The generator x of K⟨x, y⟩. -/
noncomputable def x (K : Type) [Field K] : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0

/-- The generator y of K⟨x, y⟩. -/
noncomputable def y (K : Type) [Field K] : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1

/-- The relations x² = 0 and xy + y² = 0. -/
def rel (K : Type) [Field K] : FreeAlgebra K (Fin 2) → FreeAlgebra K (Fin 2) → Prop :=
  fun a b => b = 0 ∧ (a = x K * x K ∨ a = x K * y K + y K * y K)

/-- A_f = K⟨x, y⟩ / ⟨x², xy + y²⟩. -/
abbrev A (K : Type) [Field K] := RingQuot (rel K)

theorem main : ∀ (K : Type) [Field K],
    FiniteDimensional K (A K) ∧ Module.finrank K (A K) = 6 ∧
    ∀ a b c d : Fin 2, RingQuot.mkAlgHom K (rel K)
      (FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c * FreeAlgebra.ι K d) = 0 := by
  sorry

end OMA.S_mo_452806
