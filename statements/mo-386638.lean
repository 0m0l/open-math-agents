import Mathlib

/-!
# Explicit isomorphism for equivariant differential forms

Source: https://mathoverflow.net/questions/386638/g-equivariant-differential-forms
Credit: @kent234535

The Lie algebra is written in real linear coordinates. Its symmetric dual
algebra becomes the scalar polynomial algebra. The space of differential
forms can be replaced by any real representation V, without assuming that
V is finite dimensional. Polynomial maps to V are finite linear combinations
of scalar polynomials times constant vectors.

The two actions used here are precisely precomposition by the inverse on
the scalar polynomial factor and the given action on the vector factor.
The isomorphism is characterized by evaluating simple tensors. The source
and target scopes are the invariant tensors and the equivariant polynomial
maps, respectively.
-/

namespace OMA.S_mo_386638

open scoped TensorProduct

abbrev Input (n : ℕ) := Fin n → ℝ
abbrev ScalarPoly (n : ℕ) := MvPolynomial (Fin n) ℝ

variable (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]

/-- A scalar polynomial multiplying a fixed vector. -/
noncomputable def elementary (p : ScalarPoly n) (v : V) : Input n → V :=
  fun x => MvPolynomial.eval x p • v

noncomputable def evalTensor :
    ScalarPoly n ⊗[ℝ] V →ₗ[ℝ] (Input n → V) :=
  TensorProduct.lift {
    toFun := fun p => {
      toFun := elementary n V p
      map_add' := fun v w => funext fun x => smul_add _ _ _
      map_smul' := fun r v => funext fun x => smul_comm _ _ _ }
    map_add' := fun p q => LinearMap.ext fun v => funext fun x => by
      simp [elementary, add_smul]
    map_smul' := fun r p => LinearMap.ext fun v => funext fun x => by
      simp [elementary, smul_eq_mul, mul_smul] }

noncomputable def polynomialMaps : Submodule ℝ (Input n → V) :=
  Submodule.span ℝ {f | ∃ p v, f = elementary n V p v}

noncomputable def pullback (T : Input n →ₗ[ℝ] Input n) :
    ScalarPoly n →ₐ[ℝ] ScalarPoly n :=
  MvPolynomial.bind₁ fun j =>
    ∑ i, MvPolynomial.C (T (Pi.single i 1) j) * MvPolynomial.X i

variable {G : Type} [Group G]
  (U : G →* (Input n ≃ₗ[ℝ] Input n)) (A : G →* (V ≃ₗ[ℝ] V))

noncomputable def tensorAction (g : G) : ScalarPoly n ⊗[ℝ] V →ₗ[ℝ] ScalarPoly n ⊗[ℝ] V :=
  TensorProduct.map (pullback n (U g⁻¹).toLinearMap).toLinearMap (A g).toLinearMap

noncomputable def invariantTensors : Submodule ℝ (ScalarPoly n ⊗[ℝ] V) where
  carrier := {t | ∀ g, tensorAction n V U A g t = t}
  zero_mem' := fun g => map_zero _
  add_mem' := fun ht hs g => by simp [ht g, hs g]
  smul_mem' := fun r t ht g => by simp [ht g]

noncomputable def equivariantPolynomialMaps : Submodule ℝ (Input n → V) where
  carrier := {f | f ∈ polynomialMaps n V ∧ ∀ g x, f (U g x) = A g (f x)}
  zero_mem' := ⟨Submodule.zero_mem _, fun g x => by simp⟩
  add_mem' := fun ⟨hp, hf⟩ ⟨hq, hg⟩ => ⟨Submodule.add_mem _ hp hq, fun g x => by
    simpa only [Pi.add_apply, map_add, hf g x, hg g x]⟩
  smul_mem' := fun r f ⟨hp, hf⟩ => ⟨Submodule.smul_mem _ r hp, fun g x => by
    simpa only [Pi.smul_apply, map_smul, hf g x]⟩

theorem main :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] (G : Type) [Group G]
      (U : G →* (Input n ≃ₗ[ℝ] Input n)) (A : G →* (V ≃ₗ[ℝ] V)),
      ∃ e : invariantTensors n V U A ≃ₗ[ℝ] equivariantPolynomialMaps n V U A,
        ∀ t, (e t).val = evalTensor n V t.val := by
  sorry

end OMA.S_mo_386638
