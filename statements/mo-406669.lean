import Mathlib

/-!
# Parity of the number of vanishing cycles in a Lefschetz pencil

Source: https://mathoverflow.net/questions/406669

The source asserts that a generic hyperplane Lefschetz pencil on a smooth complex
projective variety of even dimension has an even number of vanishing cycles. The
discussion counts cycles with one occurrence for each critical point. It also asks
a separate question about the even dimension of their span in homology.

We formulate the count assertion on the quadratic Veronese surface, the
counterexample suggested in the discussion. Hyperplanes on this surface pull back
to all conics in the complex projective plane, given by symmetric matrices.
A pencil is given by two independent such matrices and has parameter space the
complex projective line. At a base point the two conic gradients must be independent.
A singular conic has one ordinary node precisely when its matrix has a
one-dimensional kernel. Thus for a pencil with these conditions and finitely many
singular members, singular parameters count the critical points, with one per
member. A disproof in this family refutes the asserted even count for smooth
surfaces and hence for even-dimensional varieties. It leaves the question
about the dimension of the span separate.
-/

namespace OMA.S_mo_406669

abbrev Conic := Matrix (Fin 3) (Fin 3) ℂ

abbrev Parameter := Projectivization ℂ (Fin 2 → ℂ)

/-- The conic with projective parameter represented by `p`. -/
def member (A B : Conic) (p : Fin 2 → ℂ) : Conic :=
  p 0 • A + p 1 • B

/-- Projective parameters for which the conic has a singular point. The
gradient on homogeneous coordinates is twice the matrix applied to the point. -/
def singularParameters (A B : Conic) : Set Parameter :=
  {q | ∃ (p : Fin 2 → ℂ) (hp : p ≠ 0), Projectivization.mk ℂ p hp = q ∧
    ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (member A B p).mulVec x = 0}

/-- The algebraic Lefschetz conditions for a pencil of conics. The base locus
is transverse, and a singular member has exactly one singular point, a node. -/
def IsLefschetz (A B : Conic) : Prop :=
  A.IsSymm ∧ B.IsSymm ∧
  (∀ p : Fin 2 → ℂ, p ≠ 0 → member A B p ≠ 0) ∧
  (∀ x : Fin 3 → ℂ, x ≠ 0 → dotProduct x (A.mulVec x) = 0 →
    dotProduct x (B.mulVec x) = 0 →
    ∀ p : Fin 2 → ℂ, p ≠ 0 → (member A B p).mulVec x ≠ 0) ∧
  (∀ p : Fin 2 → ℂ, p ≠ 0 →
    (∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (member A B p).mulVec x = 0) →
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      ∀ x : Fin 3 → ℂ, (member A B p).mulVec x = 0 ↔ ∃ c : ℂ, x = c • v) ∧
  (singularParameters A B).Finite

theorem main :
    ∀ A B : Conic, IsLefschetz A B → Even (singularParameters A B).ncard := by
  sorry

end OMA.S_mo_406669
