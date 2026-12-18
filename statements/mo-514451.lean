import Mathlib

/-!
# Embedding a nonreduced scheme in a variety

Source: https://mathoverflow.net/questions/514451 (Timofey), Question 1.
Credit: @deepqntm

A variety over the field `k` means an integral separated finite-type `k`-scheme, with
finite type expressed by local finite type and quasi-compactness of the structure map. The
reduction of `X` is the closed subscheme defined by the nilradical ideal sheaf. The
structural morphism of that subscheme is the composite with the structural morphism of
`X`. Both structural morphisms are over `Spec k`, and the equation in the conclusion
requires the closed immersion to be a `k`-morphism. The ambient variety is subject to the
integrality, separatedness and finite-type conditions above.
-/

namespace OMA.S_mo_514451

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)),
      LocallyOfFiniteType f → QuasiCompact f → ¬ IsReduced X →
      IsIntegral X.nilradical.subscheme → IsSeparated (X.nilradical.subschemeι ≫ f) →
      ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y),
        IsIntegral Y ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
          IsClosedImmersion i ∧ i ≫ g = f := by
  sorry

end OMA.S_mo_514451
