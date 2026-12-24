import Mathlib

/-!
Source: https://mathoverflow.net/questions/497240
Credit: @Kay0k1

Discrete ordinary abelian groups only. Any isomorphism-closed class containing the integers and closed under arbitrary free sums and quotients contains every abelian group, by explicit evaluation. No derived or condensed classification.
-/

namespace OMA.S_mo_497240

theorem main :
  ∀ P : ∀ A : Type, [AddCommGroup A] → Prop,
    P ℤ → (∀ I : Type, P ℤ → P (I →₀ ℤ)) →
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B),
      Function.Surjective f → P A → P B) →
    ∀ B : Type, [AddCommGroup B] → P B := by
  sorry

end OMA.S_mo_497240
