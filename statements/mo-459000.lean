import Mathlib

/-!
# Idempotent-Triangle Recollement for Solidification (MO 459000)

Source: https://mathoverflow.net/q/459000
Claim location: Question body (idempotency of `A = Z((T⁻¹))/Z[T][-1]` and vanishing of
`RHom(Z((T⁻¹)), RHom(A, M))`) and comment 1 (symmetric monoidal recollement / idempotent
algebra machinery).

In a symmetric monoidal closed pretriangulated category `C` where tensoring on the left
with any object and internal Hom into any object send the distinguished triangle
`T : A →[α] 𝟙_ C →[ι] B → A⟦1⟧` to distinguished triangles, assume `A` is idempotent in
the sense that `A ◁ α : A ⊗ A ⟶ A ⊗ 𝟙_ C` is an isomorphism. Then:
1. `A ⊗ B` and `B ⊗ A` are zero objects;
2. `B ◁ ι : B ⊗ 𝟙_ C ⟶ B ⊗ B` and `ι ▷ B : 𝟙_ C ⊗ B ⟶ B ⊗ B` are isomorphisms (so `B`
   is an idempotent object / `B ⊗ B ≅ B`);
3. For every `M`, the canonical map `pre α : (𝟙_ C ⟶[C] (A ⟶[C] M)) ⟶ (A ⟶[C] (A ⟶[C] M))`
   is an isomorphism (hence `(A ⟶[C] (A ⟶[C] M)) ≅ (A ⟶[C] M)`) and
   `(B ⟶[C] (A ⟶[C] M))` is a zero object;
4. Dually, for every `M`, `pre ι : (B ⟶[C] (B ⟶[C] M)) ⟶ (𝟙_ C ⟶[C] (B ⟶[C] M))` is an
   isomorphism (hence `(B ⟶[C] (B ⟶[C] M)) ≅ (B ⟶[C] M)`) and `(A ⟶[C] (B ⟶[C] M))` is
   a zero object;
5. For every `N`, the following are equivalent (`A`-complete / solid objects):
   `IsIso ((MonoidalClosed.pre α).app N)`, `∃ M, Nonempty (N ≅ (A ⟶[C] M))`, and
   `IsZero (B ⟶[C] N)`;
6. Dually, for every `N`, the following are equivalent (`B`-local objects):
   `IsIso ((MonoidalClosed.pre ι).app N)`, `∃ M, Nonempty (N ≅ (B ⟶[C] M))`, and
   `IsZero (A ⟶[C] N)`.

This formalizes the general categorical idempotent-triangle / symmetric monoidal
recollement mechanism requested in the question and comment 1; it does not construct
the light condensed / solid derived category or prove that `Z((T⁻¹))/Z[T][-1]` is
idempotent in the solid tensor product.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_459000

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated

theorem main : ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C) (_hT : T ∈ distTriang C) (_hobj2 : T.obj₂ = 𝟙_ C) (_hA_idem : IsIso (T.obj₁ ◁ T.mor₁)) (_htensor_exact : ∀ X : C, ∃ T' : Triangle C, T' ∈ distTriang C ∧ T'.obj₁ = X ⊗ T.obj₁ ∧ T'.obj₂ = X ⊗ T.obj₂ ∧ T'.obj₃ = X ⊗ T.obj₃ ∧ HEq T'.mor₁ (X ◁ T.mor₁) ∧ HEq T'.mor₂ (X ◁ T.mor₂)) (_hihom_exact : ∀ N : C, ∃ T' : Triangle C, T' ∈ distTriang C ∧ T'.obj₁ = (T.obj₃ ⟶[C] N) ∧ T'.obj₂ = (T.obj₂ ⟶[C] N) ∧ T'.obj₃ = (T.obj₁ ⟶[C] N) ∧ HEq T'.mor₁ ((MonoidalClosed.pre T.mor₂).app N) ∧ HEq T'.mor₂ ((MonoidalClosed.pre T.mor₁).app N)), IsZero (T.obj₁ ⊗ T.obj₃) ∧ IsZero (T.obj₃ ⊗ T.obj₁) ∧ IsIso (T.obj₃ ◁ T.mor₂) ∧ IsIso (T.mor₂ ▷ T.obj₃) ∧ Nonempty (T.obj₃ ⊗ T.obj₃ ≅ T.obj₃) ∧ (∀ M : C, IsIso ((MonoidalClosed.pre T.mor₁).app (T.obj₁ ⟶[C] M)) ∧ Nonempty ((T.obj₁ ⟶[C] (T.obj₁ ⟶[C] M)) ≅ (T.obj₁ ⟶[C] M)) ∧ IsZero (T.obj₃ ⟶[C] (T.obj₁ ⟶[C] M))) ∧ (∀ M : C, IsIso ((MonoidalClosed.pre T.mor₂).app (T.obj₃ ⟶[C] M)) ∧ Nonempty ((T.obj₃ ⟶[C] (T.obj₃ ⟶[C] M)) ≅ (T.obj₃ ⟶[C] M)) ∧ IsZero (T.obj₁ ⟶[C] (T.obj₃ ⟶[C] M))) ∧ (∀ N : C, (IsIso ((MonoidalClosed.pre T.mor₁).app N) ↔ ∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M))) ∧ ((∃ M : C, Nonempty (N ≅ (T.obj₁ ⟶[C] M))) ↔ IsZero (T.obj₃ ⟶[C] N))) ∧ (∀ N : C, (IsIso ((MonoidalClosed.pre T.mor₂).app N) ↔ ∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M))) ∧ ((∃ M : C, Nonempty (N ≅ (T.obj₃ ⟶[C] M))) ↔ IsZero (T.obj₁ ⟶[C] N))) := by sorry

end OMA.S_mo_459000
