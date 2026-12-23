import Mathlib.Tactic.Ring

namespace OMA.S_mo_394516

/-- 4x4 matrices over a commutative ring R, modeling elements of SL_4(R). -/
abbrev Mat4 (R : Type) := Fin 4 → Fin 4 → R

/-- Matrix multiplication on 4x4 matrices. -/
def matMul {R : Type} [CommRing R] (A B : Mat4 R) : Mat4 R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- The 2x2 generalized minor Delta_{{i1, i2}, {j1, j2}}(A) for the second fundamental
representation V(omega_2) = /\^2 R^4 of SL_4. -/
def minor2 {R : Type} [CommRing R] (A : Mat4 R) (i₁ i₂ j₁ j₂ : Fin 4) : R :=
  A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁

/-- The flag minor (Plucker coordinate) Delta_{{i1, i2}, {0, 1}}(A) in R[SL_4 / U]. -/
def flagMinor2 {R : Type} [CommRing R] (A : Mat4 R) (i₁ i₂ : Fin 4) : R :=
  minor2 A i₁ i₂ 0 1

/-- Predicate for a unit upper-triangular matrix U in the maximal unipotent subgroup U_4(R). -/
def isUnitUpper {R : Type} [CommRing R] (U : Mat4 R) : Prop :=
  (∀ i : Fin 4, U i i = 1) ∧ (∀ i j : Fin 4, j < i → U i j = 0)

/-- Diagonal torus element diag(t_0, t_1, t_2, t_3) in T_4(R). -/
def diagMat {R : Type} [CommRing R] (t : Fin 4 → R) : Mat4 R :=
  fun i j => if i = j then t i else 0

/-- Relationship between generalized minors, the fundamental representation V(omega_2) = /\^2 R^4,
and the coordinate ring of the flag variety for SL_4 over any commutative ring R:
1. Right-U-invariance: every flag minor descends to a function on the flag variety G/U;
2. Torus weight equivariance: right-multiplying by diag(t) scales flag minors by omega_2(t) = t_0 * t_1;
3. Representation matrix-coefficient law (Cauchy-Binet): generalized minors minor2(A) give the
   6x6 action of A on the 6-element flag-minor basis of V(omega_2);
4. Defining Grassmann-Plucker relation in the flag variety coordinate ring;
5. Linear independence of the 6 flag minors, confirming they form a basis of V(omega_2)^*. -/
theorem main :
    (∀ (R : Type) [CommRing R] (A U : Mat4 R), isUnitUpper U → ∀ i₁ i₂ : Fin 4,
      flagMinor2 (matMul A U) i₁ i₂ = flagMinor2 A i₁ i₂) ∧
    (∀ (R : Type) [CommRing R] (A : Mat4 R) (t : Fin 4 → R) (i₁ i₂ : Fin 4),
      flagMinor2 (matMul A (diagMat t)) i₁ i₂ = (t 0 * t 1) * flagMinor2 A i₁ i₂) ∧
    (∀ (R : Type) [CommRing R] (A B : Mat4 R) (i₁ i₂ : Fin 4),
      flagMinor2 (matMul A B) i₁ i₂ =
        minor2 A i₁ i₂ 0 1 * flagMinor2 B 0 1 +
        minor2 A i₁ i₂ 0 2 * flagMinor2 B 0 2 +
        minor2 A i₁ i₂ 0 3 * flagMinor2 B 0 3 +
        minor2 A i₁ i₂ 1 2 * flagMinor2 B 1 2 +
        minor2 A i₁ i₂ 1 3 * flagMinor2 B 1 3 +
        minor2 A i₁ i₂ 2 3 * flagMinor2 B 2 3) ∧
    (∀ (R : Type) [CommRing R] (A : Mat4 R),
      flagMinor2 A 0 1 * flagMinor2 A 2 3 -
      flagMinor2 A 0 2 * flagMinor2 A 1 3 +
      flagMinor2 A 0 3 * flagMinor2 A 1 2 = 0) ∧
    (∀ (R : Type) [CommRing R] (c01 c02 c03 c12 c13 c23 : R),
      (∀ A : Mat4 R,
        c01 * flagMinor2 A 0 1 + c02 * flagMinor2 A 0 2 + c03 * flagMinor2 A 0 3 +
        c12 * flagMinor2 A 1 2 + c13 * flagMinor2 A 1 3 + c23 * flagMinor2 A 2 3 = 0) →
      c01 = 0 ∧ c02 = 0 ∧ c03 = 0 ∧ c12 = 0 ∧ c13 = 0 ∧ c23 = 0) := by
  sorry

end OMA.S_mo_394516
