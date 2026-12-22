import Mathlib

/-!
# Common resolutions in positive characteristic

Source: https://mathoverflow.net/questions/78436

The question asks whether two birational varieties in positive characteristic, each
admitting a resolution of singularities, admit a single smooth variety with
resolutions to both. Here a variety is an integral separated scheme of finite type
over the ground field, and a resolution is a proper birational morphism from a
smooth variety over that field. The question imposes no properness hypothesis on
the varieties over the field. The source mentions unspecified Frobenius splitting
properties of its examples, and also asks about the general problem.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OMA.S_mo_78436

/-- A structure morphism of an integral separated scheme of finite type over a field. -/
def IsVariety {S X : Scheme} (s : X ⟶ S) : Prop :=
  IsIntegral X ∧ IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s

/-- For integral schemes, a birational morphism is dominant and induces an
isomorphism on the function fields, which are the stalks at the generic points. -/
def ProperBirational {V X : Scheme} (f : V ⟶ X) : Prop :=
  IsProper f ∧ ∃ v : V, IsGenericPoint v Set.univ ∧
    IsGenericPoint (f v) Set.univ ∧ IsIso (f.stalkMap v)

/-- A resolution by a smooth variety, with its maps over the ground field. -/
def HasResolution {S X : Scheme} (s : X ⟶ S) : Prop :=
  ∃ (V : Scheme) (t : V ⟶ S) (f : V ⟶ X),
    IsVariety t ∧ Smooth t ∧ f ≫ s = t ∧ ProperBirational f

theorem main :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p], Nat.Prime p →
      ∀ (X₁ X₂ : Scheme.{0}) (s₁ : X₁ ⟶ Spec (.of K)) (s₂ : X₂ ⟶ Spec (.of K)),
        IsVariety s₁ → IsVariety s₂ → Scheme.BirationalOver s₁ s₂ →
          HasResolution s₁ → HasResolution s₂ →
          ∃ (V : Scheme) (t : V ⟶ Spec (.of K)) (f₁ : V ⟶ X₁) (f₂ : V ⟶ X₂),
            IsVariety t ∧ Smooth t ∧ f₁ ≫ s₁ = t ∧ f₂ ≫ s₂ = t ∧
              ProperBirational f₁ ∧ ProperBirational f₂ := by
  sorry

end OMA.S_mo_78436
