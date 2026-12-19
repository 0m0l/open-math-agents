import Mathlib

/-!
# Epimorphisms in Kleisli categories: the unit-pullback condition is not necessary in general
Source: https://mathoverflow.net/questions/455320

For a monad `M` on `Type` (Lean `Monad` with `LawfulMonad`), a Kleisli morphism `R : A → M B` is
epi in the Kleisli category when `KlComp R S = KlComp R T` implies `S = T` for all `S T : B → M C`
(Kleisli composition is `R a >>= S`).  The asker observes that `R` is epi whenever the pullback of
`R` along the unit `pure : B → M B` is surjective onto `B`, i.e. whenever every `b : B` is of the
form `R a = pure b`, and (via Lumsdaine's argument, which uses self-duality of `Rel`) that this is
also necessary for the powerset monad.  He suspects it is not necessary in general.

Claim: it is not necessary in general.  There is a lawful monad `M` on `Type` and a Kleisli morphism
`R : A → M B` which is epi in the Kleisli category although no `b : B` is hit as `R a = pure b`
(so the pullback of `R` along the unit is not an epimorphism of `Type`).
(The witness is the writer monad `X ↦ X × Z/2`, where `R` is even invertible in the Kleisli category.)
-/

namespace OMA.S_mo_455320

/-- Kleisli composition `R ; S`. -/
def KlComp {M : Type → Type} [Monad M] {A B C : Type} (R : A → M B) (S : B → M C) : A → M C :=
  fun a => R a >>= S

/-- `R` is an epimorphism in the Kleisli category of `M`. -/
def KlEpi {M : Type → Type} [Monad M] {A B : Type} (R : A → M B) : Prop :=
  ∀ (C : Type) (S T : B → M C), KlComp R S = KlComp R T → S = T

theorem main :
    ∃ (M : Type → Type) (inst : Monad M), @LawfulMonad M inst ∧
      ∃ (A B : Type) (R : A → M B), @KlEpi M inst A B R ∧ ¬ (∀ b : B, ∃ a : A, R a = pure b) := by
  sorry

end OMA.S_mo_455320
