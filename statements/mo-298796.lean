import Mathlib

open CategoryTheory

namespace OMA.S_mo_298796

/-- A symmetric finite-dimensional algebra admits a nondegenerate
symmetric associative bilinear form. -/
def IsSymmetricAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ B : A →ₗ[K] A →ₗ[K] K, Function.Injective B ∧
    (∀ x y : A, B x y = B y x) ∧ ∀ x y z : A, B (x * y) z = B x (y * z)

/-- Connectedness of the algebra excludes nontrivial central idempotents. -/
def IsConnectedAlgebra (A : Type) [Ring A] : Prop :=
  ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

def EventuallyVanishingSelfExt (A : Type) [Ring A] (S : ModuleCat.{0} A) : Prop :=
  letI := HasExt.standard (ModuleCat.{0} A)
  ∃ m : ℕ, ∀ i : ℕ, m ≤ i → Subsingleton (Abelian.Ext S S i)

/-- MathOverflow 298796, first question. Can a simple module over a
connected, nonsemisimple finite-dimensional symmetric algebra have
vanishing self-Ext in all sufficiently large degrees? -/
theorem main :
    ∃ (K A : Type) (_ : Field K) (_ : Ring A) (_ : Algebra K A),
      FiniteDimensional K A ∧ IsSymmetricAlgebra K A ∧
        IsConnectedAlgebra A ∧ ¬ IsSemisimpleRing A ∧
        ∃ (S : Type) (_ : AddCommGroup S) (_ : Module A S),
          IsSimpleModule A S ∧ EventuallyVanishingSelfExt A (ModuleCat.of A S) := by
  sorry

end OMA.S_mo_298796
