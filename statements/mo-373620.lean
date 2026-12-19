import Mathlib

/-!
# Smoothness in Zariski's main theorem

Source: https://mathoverflow.net/questions/373620

Suppose that K is a field of characteristic zero, V and W are K-varieties, and f : V -> W is a
quasi-finite K-morphism with V smooth over K. Can f always be factored as V -> V' -> W with V'
a smooth K-variety, V -> V' an open immersion, and V' -> W finite? We also include the weaker
question asking whether there always exists a nonempty open subvariety V_0 of V such that f|_{V_0}
admits such a smooth finite factorization V_0 -> V' -> W.
-/

namespace OMA.S_mo_373620

open AlgebraicGeometry CategoryTheory

/-- A K-variety is an integral separated scheme of finite type over Spec K. -/
structure IsVariety (K : Type) [Field K] (X : Scheme.{0}) where
  toSpec : X ⟶ Spec (CommRingCat.of K)
  integral : IsIntegral X
  separated : IsSeparated toSpec
  finiteType : LocallyOfFiniteType toSpec
  quasiCompact : QuasiCompact toSpec

/-- Factoring a quasi-finite K-morphism from a smooth variety V through an open immersion into a
smooth variety V' and a finite morphism to W, either for V itself or for some nonempty open V₀ ≤ V. -/
theorem main :
    (∀ (K : Type) [Field K] [CharZero K] (V W : Scheme.{0})
        (hV : IsVariety K V) (hW : IsVariety K W)
        [Smooth hV.toSpec] (f : V ⟶ W) [LocallyQuasiFinite f] [QuasiCompact f]
        (_ : f ≫ hW.toSpec = hV.toSpec),
        ∃ (X' : Scheme.{0}) (hX' : IsVariety K X') (i : V ⟶ X') (g : X' ⟶ W),
          Smooth hX'.toSpec ∧ IsOpenImmersion i ∧ IsFinite g ∧
            i ≫ g = f ∧ g ≫ hW.toSpec = hX'.toSpec ∧ i ≫ hX'.toSpec = hV.toSpec) ∨
    (∀ (K : Type) [Field K] [CharZero K] (V W : Scheme.{0})
        (hV : IsVariety K V) (hW : IsVariety K W)
        [Smooth hV.toSpec] (f : V ⟶ W) [LocallyQuasiFinite f] [QuasiCompact f]
        (_ : f ≫ hW.toSpec = hV.toSpec),
        ∃ (V₀ : V.Opens) (_ : Nonempty V₀) (X' : Scheme.{0}) (hX' : IsVariety K X')
          (i : V₀.toScheme ⟶ X') (g : X' ⟶ W),
          Smooth hX'.toSpec ∧ IsOpenImmersion i ∧ IsFinite g ∧
            i ≫ g = V₀.ι ≫ f ∧ g ≫ hW.toSpec = hX'.toSpec ∧
            i ≫ hX'.toSpec = V₀.ι ≫ hV.toSpec) := by
  sorry

end OMA.S_mo_373620
