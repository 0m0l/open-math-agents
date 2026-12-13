import Mathlib

/-!
A counterexample in the unitary form of the connected algebraic group
`SL₃` over an algebraic closure of `𝔽₂`. In an orthonormal basis its
Frobenius sends `X` to the inverse transpose of the entrywise square of
`X`. The conjugates of the determinant-one diagonal torus are precisely
the maximal tori of `SL₃` over the algebraically closed field.

https://mathoverflow.net/questions/332689
-/

namespace OMA.S_mo_332689

abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K

/-- The unitary adjoint, applying the square map before transposing. -/
def adj {K : Type*} [Field K] [CharP K 2] (X : Mat K) : Mat K :=
  (X.map (frobenius K 2)).transpose

noncomputable def conjugate {K : Type*} [Field K] (B X : Mat K) : Mat K :=
  B * X * B⁻¹

/-- A full maximal torus of the determinant-one group in the basis `B`. -/
noncomputable def torus {K : Type*} [Field K] (B : Mat K) : Set (Mat K) :=
  {X | ∃ d : Fin 3 → K, (∏ i, d i) = 1 ∧ X = conjugate B (Matrix.diagonal d)}

/-- On the determinant-one group, `adj X * Y = 1` says that `Y = F(X)`. -/
def stable {K : Type*} [Field K] [CharP K 2] (T : Set (Mat K)) : Prop :=
  ∀ X Y : Mat K, X.det = 1 → Y.det = 1 → adj X * Y = 1 → (X ∈ T ↔ Y ∈ T)

def rational {K : Type*} [Field K] [CharP K 2] (X : Mat K) : Prop :=
  X.det = 1 ∧ adj X * X = 1

theorem main :
    ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
      ∃ B C : Mat K, B.det ≠ 0 ∧ C.det ≠ 0 ∧
        stable (torus B) ∧ stable (torus C) ∧
        {X | X ∈ torus B ∧ rational X} = {X | X ∈ torus C ∧ rational X} ∧
        ¬ ∃ g : Mat K, rational g ∧ ∀ X : Mat K,
          X ∈ torus B ↔ conjugate g X ∈ torus C := by sorry

end OMA.S_mo_332689
