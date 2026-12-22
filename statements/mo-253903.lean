import Mathlib

/-!
# Lifting a local section to a global section along a homomorphism of quasi-coherent sheaves

Source: https://mathoverflow.net/questions/253903
Credit: @bufoproover

For an arbitrary scheme X, is there a basis B for the topology of X such that
for every quasi-coherent sheaf M of O_X-modules, every U in B, and every section
s of M over U, there is a homomorphism α : M ⟶ M' to a quasi-coherent sheaf
M' of O_X-modules whose restriction to U is injective and for which α(s) is
the restriction of a global section of M'?

The basis is chosen once for X and need not consist of affine opens. Injectivity
on U means that the restriction of α along the open immersion U ⟶ X is a
monomorphism of sheaves of modules; no injectivity is required outside U.
Global sections are sections over the top open, and a lift is a section
whose restriction to U equals the image of s under α on sections over U.
-/

namespace OMA.S_mo_253903

open AlgebraicGeometry CategoryTheory Opposite

theorem main :
    ∀ X : Scheme,
      let F := Scheme.Modules.toPresheaf X
      ∃ B : Set X.Opens, TopologicalSpace.Opens.IsBasis B ∧
        ∀ (M : X.Modules), M.IsQuasicoherent →
          ∀ (U : X.Opens), U ∈ B →
            ∀ s : ↥((F.obj M).obj (op U)),
              ∃ (M' : X.Modules) (α : M ⟶ M'),
                M'.IsQuasicoherent ∧
                  Mono ((Scheme.Modules.restrictFunctor U.ι).map α) ∧
                    ∃ t : ↥((F.obj M').obj (op (⊤ : X.Opens))),
                      (ConcreteCategory.hom
                        ((F.obj M').map (TopologicalSpace.Opens.leTop U).op)) t =
                        (ConcreteCategory.hom ((F.map α).app (op U))) s := by
  sorry

end OMA.S_mo_253903
