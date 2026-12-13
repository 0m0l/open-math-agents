import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Index-preserving places for Schur algebras

Source: https://mathoverflow.net/questions/336726
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The question asks whether a constant Schur algebra over an abelian number
field has a specialization at a place with the same index as its generic
fiber. A Schur algebra is central simple and spanned by a finite group of
units. We take the function field to have positive transcendence degree so
that it can have proper valuation rings containing the base field.
-/

open scoped TensorProduct

namespace OMA.S_mo_336726

/-- The degree of the division algebra in the matrix decomposition of A. -/
def HasIndex (F A : Type) [Field F] [Ring A] [Algebra F A] (d : ℕ) : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra F D) (n : ℕ),
    n ≠ 0 ∧ Module.finrank F D = d ^ 2 ∧
      Nonempty (A ≃ₐ[F] Matrix (Fin n) (Fin n) D)

/-- The image of a finite group of units spans the algebra over the base field. -/
def HasSchurBasis (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : G →* Aˣ),
    Submodule.span k (Set.range fun g => (f g : A)) = ⊤

/-- The base field maps to the residue field via the valuation ring. -/
noncomputable def residueMap (k K : Type) [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) (hV : ∀ a : k, algebraMap k K a ∈ V) :
    k →+* IsLocalRing.ResidueField V :=
  (IsLocalRing.residue V).comp ((algebraMap k K).codRestrict V.toSubring hV)

/-- A proper place preserves the index after base change of a constant Schur algebra. -/
theorem main :
    ∀ (k K A : Type) [Field k] [Field K] [Ring A] [Nontrivial A]
      [Algebra ℚ k] [FiniteDimensional ℚ k] [IsGalois ℚ k]
      [Algebra k K] [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A],
      (∀ f g : k ≃ₐ[ℚ] k, f * g = g * f) →
      (∃ s : Finset K, IntermediateField.adjoin k (s : Set K) = ⊤) →
      ¬ Algebra.IsAlgebraic k K →
      (∀ a : A, (∀ b : A, a * b = b * a) → ∃ t : k, algebraMap k A t = a) →
      HasSchurBasis k A →
      ∃ (V : ValuationSubring K) (hV : ∀ a : k, algebraMap k K a ∈ V),
        V ≠ ⊤ ∧
        letI : Algebra k (IsLocalRing.ResidueField V) := (residueMap k K V hV).toAlgebra
        ∃ d : ℕ, HasIndex K (K ⊗[k] A) d ∧
          HasIndex (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField V ⊗[k] A) d := by
  sorry

end OMA.S_mo_336726
