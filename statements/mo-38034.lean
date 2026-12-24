import Mathlib

/-!
# Flat base change does not preserve reducedness, even along finite flat surjections
Source: https://mathoverflow.net/questions/38034

The asker takes a surjective proper universally open morphism `f : X ⟶ S` of reduced
excellent locally noetherian schemes and a flat morphism `g : T ⟶ S` with `T` reduced, and
asks (expecting a positive answer) whether the fibre product `X ×_S T` is reduced.
The claim below shows that the answer is NO: there is a field `k`, a reduced scheme `S`
of finite type over `k` (hence excellent and noetherian), reduced schemes `X`, `T`, a finite
(hence proper) flat (hence universally open) surjective morphism `f : X ⟶ S`, and a flat
morphism `g : T ⟶ S` such that the fibre product `X ×_S T` is not reduced.
(The witness is the Frobenius-type cover `Spec 𝔽₂[x] → Spec 𝔽₂[x²]`, base changed along itself.)
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_38034

theorem main : ∃ (k : Type) (_ : Field k) (S X T : Scheme.{0}) (f : X ⟶ S) (g : T ⟶ S)
    (σ : S ⟶ Spec (CommRingCat.of k)),
    IsReduced S ∧ IsReduced X ∧ IsReduced T ∧ LocallyOfFiniteType σ ∧ QuasiCompact σ ∧
    IsProper f ∧ Surjective f ∧ UniversallyOpen f ∧ Flat g ∧ ¬ IsReduced (pullback f g) := by
  sorry

end OMA.S_mo_38034
