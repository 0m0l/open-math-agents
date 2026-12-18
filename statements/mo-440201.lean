import Mathlib

/-! # Algebras sitting inside reproducing kernel Hilbert space other than multiplier algebra
https://mathoverflow.net/questions/440201 -/
namespace OMA.S_mo_440201

/-- A Hilbert realization of a space of functions, with bounded evaluation and a
point at which the reproducing vector is the constant function one. -/
def Normalized {𝕜 X E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (J : E →ₗ[𝕜] (X → 𝕜)) : Prop :=
  Function.Injective J ∧ (∀ x, Continuous (fun u => J u x)) ∧
    ∃ x₀ k, J k = 1 ∧ ∀ u, J u x₀ = inner 𝕜 k u

def AlgebrasIn {𝕜 X : Type*} [RCLike 𝕜] (H : Submodule 𝕜 (X → 𝕜)) :=
  { A : Subalgebra 𝕜 (X → 𝕜) | ∀ f ∈ A, f ∈ H }

def Multiplies {𝕜 X : Type*} [RCLike 𝕜] (H : Submodule 𝕜 (X → 𝕜))
    (f : X → 𝕜) : Prop := ∀ g ∈ H, f * g ∈ H

def ProductsIn {𝕜 X : Type*} [RCLike 𝕜] (H : Submodule 𝕜 (X → 𝕜))
    (S : Set (X → 𝕜)) : Prop := ∀ l : List (X → 𝕜), (∀ f ∈ l, f ∈ S) → l.prod ∈ H

theorem main :
    (∀ {𝕜 X E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] [CompleteSpace E] (J : E →ₗ[𝕜] (X → 𝕜)),
      Normalized J →
        (∀ S, Algebra.adjoin 𝕜 S ∈ AlgebrasIn J.range ↔ ProductsIn J.range S) ∧
        AlgebrasIn J.range = {A | ∃ S, ProductsIn J.range S ∧ A = Algebra.adjoin 𝕜 S} ∧
        ∃ M : Subalgebra 𝕜 (X → 𝕜), M ∈ AlgebrasIn J.range ∧
          ∀ f, f ∈ M ↔ Multiplies J.range f) ∧
    (∃ J : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ((Bool × Bool) → ℝ),
      Normalized J ∧ ∃ A ∈ AlgebrasIn J.range, ∃ f ∈ A, ¬ Multiplies J.range f) := by
  sorry
end OMA.S_mo_440201
