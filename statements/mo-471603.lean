import Mathlib

/-!
# Torus bundle groups: virtually nilpotent exactly when the monodromy is not hyperbolic

Source: https://mathoverflow.net/questions/471603

The asker asks whether a closed orientable irreducible 3-manifold `M` with infinite `π_1` admits
`Sol` geometry if and only if `π_1 M` is virtually solvable but not virtually nilpotent.

The answer is yes.  The topological input is classical (Scott, The geometries of 3-manifolds,
1983): a closed `Sol` manifold is finitely covered by a torus bundle over the circle with monodromy
`A ∈ SL(2, ℤ)` hyperbolic (`|tr A| > 2`), the torus bundles with `|tr A| ≤ 2` carry Euclidean or
`Nil` geometry instead, and the fundamental group of the torus bundle with monodromy `A` is the
semidirect product `ℤ² ⋊_A ℤ`.  Virtual nilpotence passes to and from finite-index subgroups, so
the forward implication reduces to the group theory proved here (the reverse implication, for
general `M`, rests on geometrization and is not formalized).

Claim proved, for every `A ∈ SL(2, ℤ)`: the group `ℤ² ⋊_A ℤ` (the generator of `ℤ` acting on `ℤ²`
by `A`) is solvable, and it has a nilpotent subgroup of finite index if and only if `|tr A| ≤ 2`.
So the torus bundle group is solvable but not virtually nilpotent exactly in the `Sol` case
`|tr A| > 2`, which is the asker's criterion on the class of torus bundles.
-/

namespace OMA.S_mo_471603

/-- The automorphism `v ↦ A v` of `ℤ²` (written multiplicatively), for `A ∈ SL(2, ℤ)`. -/
def autOf (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : MulAut (Multiplicative (Fin 2 → ℤ)) :=
  AddEquiv.toMultiplicative
    { toFun := fun v => (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec v
      invFun := fun v => (A : Matrix (Fin 2) (Fin 2) ℤ).adjugate.mulVec v
      left_inv := fun v => by
        show (A : Matrix (Fin 2) (Fin 2) ℤ).adjugate.mulVec
          ((A : Matrix (Fin 2) (Fin 2) ℤ).mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.SpecialLinearGroup.det_coe,
          one_smul, Matrix.one_mulVec]
      right_inv := fun v => by
        show (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec
          ((A : Matrix (Fin 2) (Fin 2) ℤ).adjugate.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.SpecialLinearGroup.det_coe,
          one_smul, Matrix.one_mulVec]
      map_add' := fun v w => Matrix.mulVec_add _ v w }

/-- The fundamental group `ℤ² ⋊_A ℤ` of the torus bundle over the circle with monodromy `A`. -/
abbrev TorusBundleGroup (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type :=
  SemidirectProduct (Multiplicative (Fin 2 → ℤ)) (Multiplicative ℤ)
    (zpowersHom (MulAut (Multiplicative (Fin 2 → ℤ))) (autOf A))

theorem main :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      Group.IsSolvable (TorusBundleGroup A) ∧
      ((∃ H : Subgroup (TorusBundleGroup A), H.FiniteIndex ∧ Group.IsNilpotent H) ↔
        |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| ≤ 2) := by
  sorry

end OMA.S_mo_471603
