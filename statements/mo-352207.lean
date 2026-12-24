import Mathlib

/-!
# Flatness of enriched Hom-modules vs. preserving quasi-isomorphisms (dg-category remark)

Source: https://mathoverflow.net/questions/352207
This formalizes and sharpens the second answer (score 1) on the question, which remarks that
flatness of a `k`-linear dg-category means all enriched Hom-objects are flat as `k`-modules,
i.e. tensoring with each Hom-object preserves quasi-isomorphisms:
1. For a single `R`-module `M` over any commutative ring `R` (the degree-0 enriched Hom case),
   `Module.Flat R M` is equivalent both to `(MonoidalCategory.tensorLeft M).PreservesHomology`
   and to `((MonoidalCategory.tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ))`
   preserving all quasi-isomorphisms of `ℤ`-indexed cochain complexes of `R`-modules.
2. Over any field `K` (including characteristic zero, the setting of the question), every
   `K`-module `M` is flat and `(MonoidalCategory.tensorLeft M).mapHomologicalComplex _` preserves
   all quasi-isomorphisms of cochain complexes, and tensoring any acyclic cochain complex over
   `K` with any `K`-module `N` preserves acyclicity.
3. For general unbounded `ℤ`-graded cochain complexes over a commutative ring `R` (when `R` is
   not a field), degreewise flatness alone does NOT suffice for K-flatness: over `R = ZMod 4`,
   the periodic multiplication-by-`2` complex `M` has every term flat (`ZMod 4`) and is acyclic
   (so `zeroComplex ⟶ M` is a quasi-isomorphism), yet tensoring on the right with `N = ZMod 2`
   yields a complex with zero differentials and nontrivial degree-`0` homology, so the induced map
   `zeroComplex ⊗ N ⟶ M ⊗ N` is not a quasi-isomorphism.

Not formalized: the `∞`-stable category equivalence `QC(Y ×_Z W) ≃ QC(Y) ⊗_{QC(Z)} QC(W)` from
the question body or Toën's derived tensor product of dg-categories from the first answer.

Credit: @yhay81
-/

namespace OMA.S_mo_352207

open CategoryTheory HomologicalComplex MonoidalCategory

universe u

def zeroComplex : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ where
  X _ := ModuleCat.of (ZMod 4) PUnit
  d _ _ := 0

def twoComplex : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ where
  X _ := ModuleCat.of (ZMod 4) (ZMod 4)
  d i j :=
    if i + 1 = j then
      ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4))
    else 0
  shape i j hij := by
    change i + 1 ≠ j at hij
    simp [hij]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    simp only [hij, hjk, ↓reduceIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ZMod 4) * ((2 : ZMod 4) * x) = 0
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [← mul_assoc, h4, zero_mul]

def mod2Module : ModuleCat.{0} (ZMod 4) :=
  letI : Module (ZMod 4) (ZMod 2) :=
    Module.compHom (ZMod 2) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  ModuleCat.of (ZMod 4) (ZMod 2)

theorem main :
    (∀ {R : Type u} [CommRing R] (M : ModuleCat.{u} R),
      (Module.Flat R M ↔ (MonoidalCategory.tensorLeft M).PreservesHomology) ∧
      (Module.Flat R M ↔
        ∀ {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L),
          QuasiIso f →
            QuasiIso (((MonoidalCategory.tensorLeft M).mapHomologicalComplex
              (ComplexShape.up ℤ)).map f))) ∧
    (∀ {K : Type u} [Field K] (M : ModuleCat.{u} K),
      Module.Flat K M ∧
      (∀ {C₁ C₂ : CochainComplex (ModuleCat.{u} K) ℤ} (f : C₁ ⟶ C₂),
        QuasiIso f →
          QuasiIso (((MonoidalCategory.tensorLeft M).mapHomologicalComplex
            (ComplexShape.up ℤ)).map f)) ∧
      (∀ (C : CochainComplex (ModuleCat.{u} K) ℤ),
        (∀ n : ℤ, C.ExactAt n) →
          ∀ n : ℤ,
            (((MonoidalCategory.tensorRight M).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj C).ExactAt n)) ∧
    ((∀ n : ℤ, Module.Flat (ZMod 4) (twoComplex.X n)) ∧
      QuasiIso (0 : zeroComplex ⟶ twoComplex) ∧
      ¬ QuasiIso (((MonoidalCategory.tensorRight mod2Module).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (0 : zeroComplex ⟶ twoComplex))) := by
  sorry

end OMA.S_mo_352207
