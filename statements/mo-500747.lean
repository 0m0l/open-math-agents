import Mathlib

/-!
# MathOverflow 500747: Lifting to a morphism between schemes

Source: https://mathoverflow.net/questions/500747
Credit: @YevhenDiachenko0

Question (title question, first paragraph): let X and Y be smooth varieties over an algebraically
closed field k, and suppose that for every field extension L/k we are given a map X(L) → Y(L) on
L-points. Is it true that this gives rise to a morphism X → Y?
Conventions: a k-scheme is an object of `Over (Spec k)`; a smooth variety is an integral, separated
k-scheme of finite type (locally of finite type and quasi-compact) whose structure morphism is
smooth. X(L) is the set of morphisms Spec L ⟶ X over Spec k, for fields L in `Type` with a
k-algebra structure. We even assume that the maps are natural in L (compatible with every
k-embedding L → L'), which only weakens the claim; giving rise to a morphism means that there is a
morphism f : X ⟶ Y over k whose composition with each L-point is the given map.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_500747

/-- `X` (a scheme over `Spec k`, i.e. an object of `Over (Spec k)`) is a smooth variety over `k`:
integral, separated, of finite type (locally of finite type and quasi-compact) and smooth. -/
def IsSmoothVariety (k : Type) [Field k] (X : Over (Spec (CommRingCat.of k))) : Prop :=
  IsIntegral X.left ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
    Smooth X.hom

/-- The `k`-scheme `Spec L` for a field extension `L / k`. -/
noncomputable abbrev SpecOver (k L : Type) [Field k] [Field L] [Algebra k L] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L)))

/-- The set `X(L)` of `L`-points of the `k`-scheme `X`: morphisms `Spec L ⟶ X` over `Spec k`. -/
abbrev Pts (k L : Type) [Field k] [Field L] [Algebra k L] (X : Over (Spec (CommRingCat.of k))) :=
  SpecOver k L ⟶ X

/-- The morphism `Spec L' ⟶ Spec L` over `Spec k` induced by a `k`-embedding `ι : L → L'`. -/
noncomputable def specMap {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L]
    [Algebra k L'] (ι : L →ₐ[k] L') : SpecOver k L' ⟶ SpecOver k L :=
  Over.homMk (Spec.map (CommRingCat.ofHom ι.toRingHom)) (by
    simp only [SpecOver, Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp)

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (X Y : Over (Spec (CommRingCat.of k))),
    IsSmoothVariety k X → IsSmoothVariety k Y →
    ∀ (φ : ∀ (L : Type) [Field L] [Algebra k L], Pts k L X → Pts k L Y),
      (∀ (L L' : Type) [Field L] [Field L'] [Algebra k L] [Algebra k L'] (ι : L →ₐ[k] L')
          (p : Pts k L X), φ L' (specMap ι ≫ p) = specMap ι ≫ φ L p) →
      ∃ f : X ⟶ Y, ∀ (L : Type) [Field L] [Algebra k L] (p : Pts k L X), φ L p = p ≫ f := by
  sorry

end OMA.S_mo_500747
