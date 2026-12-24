import Mathlib

/-!
# A transfer principle for condensed modules
Source: https://mathoverflow.net/questions/481366
Credit: @asieke

Use the fully faithful condensation functor assigning locally constant
maps to an ordinary module. We give a sufficient transfer rule for
arbitrary rings. The ambient subobjects and quotients of these objects
can be taken in the entire condensed category. Their classification,
including the arrows, reduces to ordinary modules. In particular a
quotient of a finite free discrete module is classified by the ordinary
theory of finitely generated modules. Here generation means generation
by global sections. No assertion concerns generation by arbitrary
compact projectives or a transfer of field theory.
-/

namespace OMA.S_mo_481366

open CategoryTheory
noncomputable section
universe u

abbrev embed (R : Type (u+1)) [Ring R] :=
  CondensedMod.LocallyConstant.functor.{u} R

abbrev points (R : Type (u+1)) [Ring R] :=
  Condensed.underlying.{u} (ModuleCat R)

abbrev counit {R : Type (u+1)} [Ring R] (M : CondensedMod.{u} R) :=
  (CondensedMod.LocallyConstant.adjunction R).counit.app M

def Generated {R : Type (u+1)} [Ring R] (M : CondensedMod.{u} R) :=
  ∃ (n : ℕ) (f : (embed R).obj (ModuleCat.of R (Fin n → R)) ⟶ M), Epi f

theorem main :
    ∀ (R : Type (u+1)) [Ring R],
      (∀ M : CondensedMod.{u} R, Mono (counit M)) ∧
      (∀ (A : ModuleCat.{u+1} R) (M : CondensedMod.{u} R) (f : M ⟶ (embed R).obj A),
        Mono f → IsIso (counit M) ∧
        ∃! g : (points R).obj M ⟶ A, Mono g ∧ (embed R).map g = counit M ≫ f) ∧
      (∀ (A : ModuleCat.{u+1} R) (M : CondensedMod.{u} R) (f : (embed R).obj A ⟶ M),
        Epi f → IsIso (counit M) ∧
        ∃! g : A ⟶ (points R).obj M, Epi g ∧ (embed R).map g ≫ counit M = f) ∧
      (∀ M : CondensedMod.{u} R, Generated M ↔
        IsIso (counit M) ∧ Module.Finite R ((points R).obj M)) ∧
      ∀ (A B : ModuleCat.{u+1} R), Nonempty (A ≅ B) ↔
        Nonempty ((embed R).obj A ≅ (embed R).obj B) := by
  sorry

end
end OMA.S_mo_481366
