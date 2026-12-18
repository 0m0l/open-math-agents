import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi

/-!
# Could we construct an inverse transform for the equivalence D^b(X) → D^b(M) between a K3 surface and its moduli space of semistable sheaves?

Source: https://mathoverflow.net/questions/269464

As explained in the top comment (accepted by the author), an inverse to an equivalence of
categories `Φ : C ⥤ D` is in particular a right adjoint to `Φ`, and conversely any right
adjoint `R : D ⥤ C` to an equivalence `Φ` is naturally isomorphic to its quasi-inverse (hence
is itself a quasi-inverse); for integral transforms with kernel `E`, the adjoint is given by
the transposed/dual kernel `Eᵀ`.
Here we formalize both halves:
1. For any equivalence of categories `e : C ≌ D`, `e.functor ⊣ e.inverse`, and any right
   adjoint `R : D ⥤ C` with `e.functor ⊣ R` is naturally isomorphic to `e.inverse`, so
   `e.functor ⋙ R ≅ 𝟭 C` and `R ⋙ e.functor ≅ 𝟭 D`.
2. For finite types `X, Y` over a commutative ring `K` and any integral kernel `E : X → Y → K`,
   the integral transform `(Φ_E f) y = ∑ x, E x y * f x` has adjoint `Φ_{Eᵀ}` with respect to
   the standard pairing `∑ x, f x * g x`.
-/

open CategoryTheory
open scoped BigOperators

namespace OMA.S_mo_269464

/-- Integral transform `(Φ_E f)(y) = ∑ x, E x y * f x` with kernel `E : X → Y → K`. -/
def integralTransform {K X Y : Type} [CommRing K] [Fintype X] (E : X → Y → K) :
    (X → K) →ₗ[K] (Y → K) where
  toFun := fun f y => ∑ x : X, E x y * f x
  map_add' f₁ f₂ := by
    funext y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm]

/-- Standard pairing `∑ x, f x * g x` on `X → K`. -/
def pairing {K X : Type} [CommRing K] [Fintype X] (f g : X → K) : K :=
  ∑ x : X, f x * g x

/-- Any right adjoint to an equivalence of categories is naturally isomorphic to its
quasi-inverse (and hence is a quasi-inverse), and the transpose kernel gives the adjoint
integral transform. -/
theorem main :
    (∀ (C D : Type) [Category C] [Category D] (e : C ≌ D),
      Nonempty (e.functor ⊣ e.inverse) ∧
      ∀ (R : D ⥤ C), Nonempty (e.functor ⊣ R) →
        Nonempty (R ≅ e.inverse) ∧
        Nonempty (e.functor ⋙ R ≅ 𝟭 C) ∧
        Nonempty (R ⋙ e.functor ≅ 𝟭 D)) ∧
    (∀ (K X Y : Type) [CommRing K] [Fintype X] [Fintype Y]
        (E : X → Y → K) (f : X → K) (g : Y → K),
      pairing (integralTransform E f) g =
        pairing f (integralTransform (fun y x => E x y) g)) := by
  sorry

end OMA.S_mo_269464
