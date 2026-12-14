import Mathlib

/-! # Conditions for long exact sequence for line bundles on curve to degenerate?
https://mathoverflow.net/questions/416791

On an affine integral base, use the module form of the displayed exact sequence
(including its endpoint exactness). A sufficient condition is that the middle
pushforward embeds as an ideal of the base and the next higher direct image is
torsion-free. The ideal need not be simple.
-/
namespace OMA.S_mo_416791

theorem main : ∀ {R A B Q C D : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Q] [Module R Q] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [Module.IsTorsionFree R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] Q) (δ : Q →ₗ[R] C) (j : C →ₗ[R] D),
    Function.Injective i → Function.Exact i p → Function.Exact p δ →
    Function.Exact δ j → Function.Surjective j →
    (∃ e : Q →ₗ[R] R, Function.Injective e) →
    Function.Bijective i ∨ Function.Bijective j := by sorry

end OMA.S_mo_416791
