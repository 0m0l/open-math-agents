import Mathlib
/-! # Maximality of the maximal tensor product of C*-algebras
https://mathoverflow.net/questions/254774 -/
namespace OMA.S_mo_254774
open scoped BigOperators

noncomputable def products {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (i : A →⋆ₐ[ℂ] C) (k : B →⋆ₐ[ℂ] C) : Submodule ℂ C :=
  Submodule.span ℂ (Set.range fun p : A × B => i p.1 * k p.2)

/-- Counterexample family with B=A (for example A=B(ℓ²)), where A admits
infinitely many isometries with pairwise orthogonal ranges. D is the maximal
self tensor product, specified by its commuting universal property. -/
theorem main : ∀ (A D : Type) [CStarAlgebra A] [CStarAlgebra D] [Nontrivial A]
    (s : ℕ → A) (_ : ∀ i j, star (s i) * s j = if i = j then 1 else 0)
    (u v : A →⋆ₐ[ℂ] D) (_ : ∀ a b, Commute (u a) (v b))
    (_ : (products u v).topologicalClosure = ⊤)
    (_ : ∀ (E : Type) [CStarAlgebra E] (f g : A →⋆ₐ[ℂ] E),
      (∀ a b, Commute (f a) (g b)) → ∃! h : D →⋆ₐ[ℂ] E, h.comp u = f ∧ h.comp v = g),
    ∃ (C : Type) (_ : CStarAlgebra C) (i k : A →⋆ₐ[ℂ] C) (φ : C →⋆ₐ[ℂ] D),
      Function.Injective i ∧ Function.Injective k ∧
      (products i k).topologicalClosure = ⊤ ∧ (products k i).topologicalClosure = ⊤ ∧
      (∀ a b, φ (i a * k b) = u a * v b) ∧ ¬ Function.Injective φ := by sorry
end OMA.S_mo_254774
