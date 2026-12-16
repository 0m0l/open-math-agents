import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Point-like Objects in the Derived Category of an Abelian Variety

This file formalizes the affirmative answer to MathOverflow 253704 concerning point-like
objects (in the sense of Bondal–Orlov) in a `k`-linear pretriangulated category `C` with
Calabi–Yau Serre functor `S ≅ shiftFunctor C g` (such as `D^b(X)` for a `g`-dimensional
abelian variety `X`, where `ω_X ≅ 𝒪_X`):

1. **Bondal–Orlov Point-like Objects (`IsPointLike k S P`)**: `S(P) ≅ P[d]` for some `d : ℤ`,
   `Hom(P, P[i]) = 0` for all `i < 0`, and `Hom(P, P) ≃ₗ[k] k`.
2. **Calabi–Yau Simplification**: Whenever `S ≅ shiftFunctor C g`, every object automatically
   satisfies `S(P) ≅ P[g]`, so `P` is point-like if and only if `Hom(P, P[i]) = 0` for `i < 0`
   and `Hom(P, P) ≃ₗ[k] k`; moreover, point-like objects are preserved under all shifts `P⟦m⟧`.
3. **Shifted Simple Heart Objects**: For any `t`-structure `t : TStructure C`, every shifted
   simple heart object `L⟦m⟧` (`t.IsLE L 0`, `t.IsGE L 0`, `End(L) ≃ₗ[k] k`) is point-like.
4. **Existence of Non-Shifted-Sheaf Point-like Objects**: Given any two simple heart objects
   `A, B` with `Hom(A, B) = 0`, `Hom(A, B⟦1⟧) = 0`, and a nonzero degree-2 extension
   `e : A ⟶ (B⟦1⟧)⟦1⟧` (such as `A = 𝒪_x`, `B = 𝒪_X` on an abelian surface where
   `Ext²(𝒪_x, 𝒪_X) ≅ k`), the cone `P` of `e` is point-like yet NOT isomorphic to `L⟦m⟧`
   for any heart object `L` and any `m : ℤ`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace OMA.S_mo_253704

universe u v

/-- An object `P` in a `k`-linear triangulated category with Serre functor `S` is point-like
(in the sense of Bondal–Orlov) if `S(P) ≅ P[d]` for some `d : ℤ`, `Hom(P, P[i]) = 0` for all
`i < 0`, and `Hom(P, P) ≃ₗ[k] k`. -/
def IsPointLike (k : Type v) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (S : C ⥤ C) (P : C) : Prop :=
  (∃ d : ℤ, Nonempty (S.obj P ≅ P⟦d⟧)) ∧
  (∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0) ∧
  Nonempty ((P ⟶ P) ≃ₗ[k] k)

/-- Main theorem for `mo-253704`: in any `k`-linear pretriangulated category `C` with
Calabi–Yau Serre functor `S ≅ shiftFunctor C g` (such as `D^b(X)` of an abelian variety `X`)
and `t`-structure `t : TStructure C`, point-like objects are characterized by negative-Ext
vanishing and `End(P) ≃ₗ[k] k`, include all shifted simple heart objects `L⟦m⟧`, are closed
under shifts, and strictly include non-shifted-sheaf cones of nonzero `Ext²` classes between
orthogonal simple heart objects. -/
theorem main :
    (∀ {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
        [HasShift C ℤ] (S : C ⥤ C) (g : ℤ),
      Nonempty (S ≅ shiftFunctor C g) →
      ∀ P : C,
        IsPointLike k S P ↔
          (∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0) ∧ Nonempty ((P ⟶ P) ≃ₗ[k] k)) ∧
    (∀ {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
        [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
        (S : C ⥤ C) (g : ℤ),
      Nonempty (S ≅ shiftFunctor C g) →
      ∀ (P : C) (m : ℤ), IsPointLike k S P ↔ IsPointLike k S (P⟦m⟧)) ∧
    (∀ {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
        [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
        [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C]
        (S : C ⥤ C) (g : ℤ) (t : TStructure C),
      Nonempty (S ≅ shiftFunctor C g) →
      ∀ (L : C) (m : ℤ),
        t.IsLE L 0 → t.IsGE L 0 → Nonempty ((L ⟶ L) ≃ₗ[k] k) →
        IsPointLike k S (L⟦m⟧)) ∧
    (∀ {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
        [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
        [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C]
        (S : C ⥤ C) (g : ℤ) (t : TStructure C),
      Nonempty (S ≅ shiftFunctor C g) →
      ∀ (A B : C),
        t.IsLE A 0 → t.IsGE A 0 → t.IsLE B 0 → t.IsGE B 0 →
        Nonempty ((A ⟶ A) ≃ₗ[k] k) → Nonempty ((B ⟶ B) ≃ₗ[k] k) →
        (∀ f : A ⟶ B, f = 0) →
        (∀ f : A ⟶ B⟦(1 : ℤ)⟧, f = 0) →
        ∀ (e : A ⟶ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧), e ≠ 0 →
        ∃ P : C,
          IsPointLike k S P ∧
          ∀ (L : C) (m : ℤ), t.IsLE L 0 → t.IsGE L 0 → IsEmpty (P ≅ L⟦m⟧)) := by
  sorry

end OMA.S_mo_253704
