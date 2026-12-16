import Mathlib

namespace OMA.S_mo_422613

abbrev Crossed (D : Type*) [DivisionRing D] := SkewMonoidAlgebra D (Multiplicative ℤ)

theorem main :
    ∀ {D L : Type*} [DivisionRing D] [DivisionRing L]
      [MulSemiringAction (Multiplicative ℤ) D]
      (j : D →+* L) (ρ : Crossed D →+* L), Function.Injective ρ →
      (∀ (s : D) (r : Crossed D), ρ (s • r) = j s * ρ r) →
    ∀ {U V T W Z : Type*} [AddCommGroup U] [Module D U] [AddCommGroup V] [Module D V]
      [AddCommGroup T] [Module D T] [AddCommGroup W] [Module L W] [AddCommGroup Z] [Module L Z]
      (up : U →ₗ[D] V) (down : V →ₗ[D] T) (incl : V →ₛₗ[j] W) (inclT : T →ₛₗ[j] Z)
      (ambientDown : W →ₗ[L] Z), Function.Injective incl → Function.Injective inclT →
      ∀ hchain : down.comp up = 0,
      (∀ v, ambientDown (incl v) = inclT (down v)) →
      Module.Finite D (LinearMap.ker down ⧸ LinearMap.range (up.codRestrict (LinearMap.ker down)
        (fun y => LinearMap.congr_fun hchain y))) →
      ∀ (x : W), ambientDown x = 0 → ∀ a : Crossed D, a ≠ 0 →
      (∀ b : Crossed D, ρ (b * a) • x ∈ Set.range incl) →
      ∃ b : Crossed D, b ≠ 0 ∧ ∃ y : U, ρ (b * a) • x = incl (up y) := by
  sorry

end OMA.S_mo_422613
