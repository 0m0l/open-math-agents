import Mathlib

/-!
# Points on Galois conjugate curves

Source: https://mathoverflow.net/questions/401695
Credit: @kent234535

An extension field is equipped with a specified embedding of the number field.
The description of the point transport holds for all schemes over that field.
In the function-field setting, geometric integrality gives the domain condition on
the tensor product with the number field: take a nonempty affine open of the base
curve, base change its coordinate ring, and localize at the nonzero elements of
the original coordinate ring. The finite Galois extension is then a field extension
of this function field.

For arbitrary extension fields the real points of a smooth projective conic over
the real quadratic number field provide a counterexample to point existence being
preserved under conjugation.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OMA.S_mo_401695

/-- The points of a scheme with structure map `p`, using the specified embedding. -/
def Points {F L : Type} [Field F] [Field L] {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) (i : F →+* L) : Type :=
  { x : Spec (CommRingCat.of L) ⟶ C //
    x ≫ p = Spec.map (CommRingCat.ofHom i) }

/-- The conjugate by a field automorphism is the same scheme with its structure
map composed with the inverse automorphism on the spectrum. -/
noncomputable def conjugate {F : Type} [Field F] {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) (σ : F ≃+* F) :
    C ⟶ Spec (CommRingCat.of F) :=
  p ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom)

/-- Existence of a point on the projective conic `x² + y² = a z²`.
A point has a nonzero homogeneous representative. The conic is smooth in
characteristic zero when the coefficient is nonzero. -/
def ConicHasPoint {F L : Type} [Field F] [Field L] (i : F →+* L) (a : F) : Prop :=
  ∃ x y z : L, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 + y ^ 2 = i a * z ^ 2

/-- Point transport for arbitrary embeddings, a conic witnessing failure of
same-embedding point existence, and point transport in the Galois case. -/
theorem main :
    (∀ (F L : Type) [Field F] [NumberField F] [Field L] (i : F →+* L)
      (σ : F ≃ₐ[ℚ] F) (C : Scheme) (p : C ⟶ Spec (CommRingCat.of F)),
      Nonempty (Points (conjugate p σ.toRingEquiv) i ≃ Points p (i.comp σ.toRingHom)) ∧
      ∀ τ : L ≃+* L, (∀ a, τ (i a) = i (σ a)) →
        Nonempty (Points p i ≃ Points (conjugate p σ.toRingEquiv) i)) ∧
    (∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* ℝ)
      (σ : F ≃ₐ[ℚ] F) (a : F),
      a ≠ 0 ∧ ConicHasPoint i a ∧ ¬ ConicHasPoint i (σ a)) ∧
    (∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L]
      [Algebra ℚ K] [Algebra ℚ L] [Algebra F L] [Algebra K L]
      [IsScalarTower ℚ F L] [IsScalarTower ℚ K L]
      [IsDomain (K ⊗[ℚ] F)] [FiniteDimensional K L] [IsGalois K L]
      (σ : F ≃ₐ[ℚ] F) (C : Scheme) (p : C ⟶ Spec (CommRingCat.of F)),
      Nonempty (Points p (algebraMap F L) ≃
        Points (conjugate p σ.toRingEquiv) (algebraMap F L))) := by
  sorry

end OMA.S_mo_401695
