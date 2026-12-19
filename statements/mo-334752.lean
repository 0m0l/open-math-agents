import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The Cartan determinant of the stable category
Source: https://mathoverflow.net/questions/334752
Credit: @titxue

The matrix uses the ground-field dimensions of stable morphism spaces, as in the
question. We list all isomorphism classes of finite indecomposable nonprojective
left modules once. Maps through finite projectives are the linear span of composites
through one regular module: a finite projective is a summand of a finite free module.
The stable Auslander algebra is the stable endomorphism ring of the direct sum.
Taking the opposite ring gives the same finiteness condition on global dimension
for a finite-dimensional algebra.
-/

namespace OMA.S_mo_334752

open CategoryTheory
open scoped ModuleCat.Algebra

def reps {A : Type} [Ring A] {n : ℕ} (M : Fin n → ModuleCat.{0} A) : Prop :=
  (∀ i, Module.Finite A (M i) ∧ Indecomposable (M i) ∧ ¬ Projective (M i)) ∧
  (∀ i j, Nonempty (M i ≅ M j) → i = j) ∧
  ∀ X : ModuleCat.{0} A, Module.Finite A X → Indecomposable X → ¬ Projective X →
    ∃ i, Nonempty (X ≅ M i)

def throughRegular (K A : Type) [Field K] [Ring A] [Algebra K A]
    (X Y : ModuleCat.{0} A) : Submodule K (X →ₗ[A] Y) :=
  Submodule.span K {f | ∃ (u : X →ₗ[A] A) (v : A →ₗ[A] Y), f = v.comp u}

noncomputable def stableCartan (K A : Type) [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (M : Fin n → ModuleCat.{0} A) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Module.finrank K ((M j →ₗ[A] M i) ⧸ throughRegular K A (M j) (M i)) : ℤ)

abbrev total {A : Type} [Ring A] {n : ℕ} (M : Fin n → ModuleCat.{0} A) :
    ModuleCat.{0} A := ModuleCat.of A ((i : Fin n) → M i)

abbrev stableEnd (K A : Type) [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (M : Fin n → ModuleCat.{0} A) :=
  RingQuot (fun f g : Module.End A (total M) =>
    f - g ∈ throughRegular K A (total M) (total M))

def finiteGlobalDimension (R : Type) [Ring R] : Prop :=
  ∃ d : ℕ, ∀ X : ModuleCat.{0} R, HasProjectiveDimensionLE X d

theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (n : ℕ) (M : Fin n → ModuleCat.{0} A), reps M →
    0 ≤ (stableCartan K A M).det ∧
      (finiteGlobalDimension (stableEnd K A M) ↔ (stableCartan K A M).det = 1) := by
  sorry

end OMA.S_mo_334752
