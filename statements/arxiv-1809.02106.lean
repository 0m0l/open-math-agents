import Mathlib

/-!
# Extension of scalars for K-linear abelian categories (Fact:extension_of_scalars)

Source: https://arxiv.org/abs/1809.02106, Definition `Definition:extend_scalars`
and Fact `Fact:extension_of_scalars` (extending scalars along a finite field
extension L/K for a K-linear abelian category C).

Conventions mapped to Mathlib:
- `ScalarExt C K L` (`C_L`) has objects `(obj, act)` where `obj : C` and
  `act : L →ₐ[K] End obj` is a `K`-algebra homomorphism, and morphisms
  `hom : M.obj ⟶ N.obj` satisfying `∀ a : L, hom ≫ N.act a = M.act a ≫ hom`.
- `resFunctor C K L : ScalarExt C K L ⥤ C` forgets the `L`-structure.
- `IsSemisimple X` means every monomorphism `ι : N ⟶ X` splits
  (`∃ r : X ⟶ N, ι ≫ r = 𝟙 N`).
- Separability `[Algebra.IsSeparable K L]` is stated explicitly (in the paper's
  applications `K` is a characteristic-0 local field, where every finite
  extension is separable; without separability, induction can fail to preserve
  semisimplicity for purely inseparable `L/K`, e.g. `F_2(t^{1/2})/F_2(t)` with
  `C = ModuleCat L`).
- For `resFunctor` preserving semisimplicity, we assume
  `IsArtinianObject ((resFunctor C K L).obj M)` (the paper applies this to
  finite-length abelian / Tannakian categories such as Weil sheaves).

Not stated here:
- The Tannakian structure on `C_L` and the rank statements (`Ind` preserves
  rank and `Res` multiplies rank by `[L : K]`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1809_02106

open CategoryTheory CategoryTheory.Limits

structure ScalarExt (C : Type 1) [Category.{0} C] [Preadditive C]
    (K L : Type) [Field K] [Field L] [Algebra K L] [Linear K C] where
  obj : C
  act : L →ₐ[K] End obj

structure ScalarExtHom {C : Type 1} [Category.{0} C] [Preadditive C]
    {K L : Type} [Field K] [Field L] [Algebra K L] [Linear K C]
    (M N : ScalarExt C K L) where
  hom : M.obj ⟶ N.obj
  comm : ∀ a : L, hom ≫ N.act a = M.act a ≫ hom

instance scalarExtCategory (C : Type 1) [Category.{0} C] [Preadditive C]
    (K L : Type) [Field K] [Field L] [Algebra K L] [Linear K C] :
    Category.{0} (ScalarExt C K L) where
  Hom M N := ScalarExtHom M N
  id M := ⟨𝟙 M.obj, fun a => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by
    rw [Category.assoc, g.comm a, ← Category.assoc, f.comm a, Category.assoc]⟩
  id_comp f := by cases f; dsimp; congr 1; exact Category.id_comp _
  comp_id f := by cases f; dsimp; congr 1; exact Category.comp_id _
  assoc f g h := by cases f; cases g; cases h; dsimp; congr 1; exact Category.assoc _ _ _

def resFunctor (C : Type 1) [Category.{0} C] [Preadditive C]
    (K L : Type) [Field K] [Field L] [Algebra K L] [Linear K C] :
    ScalarExt C K L ⥤ C where
  obj M := M.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

def IsSemisimple {D : Type 1} [Category.{0} D] (X : D) : Prop :=
  ∀ ⦃N : D⦄ (ι : N ⟶ X), Mono ι → ∃ r : X ⟶ N, ι ≫ r = 𝟙 N

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [Algebra.IsSeparable K L]
      (C : Type 1) [Category.{0} C] [Abelian C] [Linear K C],
      Nonempty (Abelian (ScalarExt C K L)) ∧
      ∃ ind : C ⥤ ScalarExt C K L,
        Nonempty (ind ⊣ resFunctor C K L) ∧
        Nonempty (resFunctor C K L ⊣ ind) ∧
        (∀ X : C, IsSemisimple X → IsSemisimple (ind.obj X)) ∧
        (∀ M : ScalarExt C K L,
          IsArtinianObject ((resFunctor C K L).obj M) →
          IsSemisimple M →
          IsSemisimple ((resFunctor C K L).obj M)) := by
  sorry

end OMA.S_arxiv_1809_02106
