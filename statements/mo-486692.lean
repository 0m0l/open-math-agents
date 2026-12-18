import Mathlib

/-!
# Induced $G$-action on the Cartier dual of a formal group scheme

Source: https://mathoverflow.net/questions/486692 (HJK, 27 January 2025)
Credit: @sobrien032

Question. Does $\alpha_\#$ actually define a right $G$-module structure on $M^\vee$?

`main` states the affirmative answer, including that the specified linear map is a unital
algebra homomorphism.

* The base `k` is an arbitrary field. The finite group scheme `G = Spec R` is given by its
  finite-dimensional dual Hopf algebra `H = Rᵛ`. It is cocommutative since `R` is commutative.
  Its multiplication may be noncommutative. `Coord k H` is `R` with its convolution product.
* The commutative affine formal group `M` is given in the continuous-dual coordinates
  `D = Aᵛ`. Thus `A` is the linear dual of `D` with the topology of pointwise convergence for
  discrete `k` (annihilators of finite-dimensional subspaces form a neighborhood basis at zero).
  The standard corresponding structure on `D` is a commutative and cocommutative Hopf algebra.
  The product of `A` is dual to the coproduct of `D`, and its completed coproduct is dual to
  the product of `D`. The Cartier dual is the affine group `Spec D`. There is no finiteness or
  connectedness restriction on `D`. Finite `M` is included when `D` is finite-dimensional.
* Completed products on the formal side are expressed in their discrete dual coordinates.
  In particular the continuous dual of `R ⊗ A` is `H ⊗ D` since `R` is finite-dimensional.
  A morphism `α` is given by `f = (α♯)ᵛ : H ⊗ D → D` as a coalgebra homomorphism.
  Equivalently its continuous pullback `α♯` is the linear dual of `f` and is an algebra map.
  `IsLeftModule` gives the action unit, action composition, preservation of the group unit and
  preservation of the group product, in that order. These are the duals of the corresponding
  diagrams on the formal group, with the same `G` parameter in both copies for the group product.
  The formal functors are filtered colimits of representable functors of finite schemes.
  By Yoneda, the diagrams express exactly the pointwise laws on finite test schemes. Preservation of the group inverse follows from the
  unit and product identities.
* The tensor-Hom identification sends `d ⊗ r` to the linear map `h ↦ r(h) • d`.
  Therefore `alphaSharp f` is exactly the map obtained by taking the transpose of `α♯`,
  currying, and using the finite dual of `H`. The target is ordered as `D ⊗ R`.
  `IsRightModule` tests the right action and group homomorphism diagrams against `H` in each
  `R` factor. Testing against `H` detects equality because `R` is its finite dual.
* The complex constant example motivates the question. It and the request for insights or
  references are not additional claims.
-/

namespace OMA.S_mo_486692

open scoped TensorProduct
open Coalgebra TensorProduct WithConv

/-- The coordinate algebra of the finite group scheme with dual Hopf algebra `H`. -/
abbrev Coord (k H : Type*) [Field k] [AddCommGroup H] [Module k H] :=
  WithConv (Module.Dual k H)

section
variable {k H B D : Type*} [Field k]
  [AddCommGroup H] [Module k H] [Module.Finite k H]
  [AddCommGroup B] [Module k B]

/-- Evaluate the finite dual tensor factor. -/
noncomputable def coeffEquiv :
    B ⊗[k] Coord k H ≃ₗ[k] (H →ₗ[k] B) :=
  TensorProduct.comm k B (Coord k H) ≪≫ₗ
    TensorProduct.congr (WithConv.linearEquiv k (Module.Dual k H)) (LinearEquiv.refl k B) ≪≫ₗ
    dualTensorHomEquiv k H B

variable [AddCommGroup D] [Module k D]

/-- The transpose followed by the finite-dimensional tensor-Hom adjunction. -/
noncomputable def alphaSharp (f : H ⊗[k] D →ₗ[k] D) :
    D →ₗ[k] D ⊗[k] Coord k H :=
  coeffEquiv.symm.toLinearMap.comp (TensorProduct.curry f).flip

/-- A coefficient of the candidate right coaction, evaluated at an element of the finite dual. -/
noncomputable def coeff (b : D →ₗ[k] D ⊗[k] Coord k H) : D →ₗ[k] H →ₗ[k] D :=
  coeffEquiv.toLinearMap.comp b

end

section
variable {k H D : Type*} [Field k] [Ring H] [HopfAlgebra k H] [IsCocomm k H]
  [CommRing D] [HopfAlgebra k D] [IsCocomm k D]

/-- The action and group-endomorphism diagrams on the formal scheme, in continuous-dual
coordinates. The coalgebra hom condition on `f` expresses that pullback is an algebra map. -/
structure IsLeftModule (f : H ⊗[k] D →ₗc[k] D) : Prop where
  action_one : ∀ x : D, f (1 ⊗ₜ[k] x) = x
  action_mul : ∀ (h j : H) (x : D), f ((h * j) ⊗ₜ[k] x) = f (h ⊗ₜ[k] f (j ⊗ₜ[k] x))
  preserves_one : ∀ h : H, f (h ⊗ₜ[k] (1 : D)) = counit (R := k) h • (1 : D)
  preserves_mul : ∀ (h : H) (x y : D),
    f (h ⊗ₜ[k] (x * y)) = LinearMap.mul' k D
      (TensorProduct.map ((TensorProduct.curry f.toLinearMap).flip x)
        ((TensorProduct.curry f.toLinearMap).flip y) (comul h))

variable [Module.Finite k H]

/-- The right-action and group-endomorphism diagrams for the algebra map `b`,
tested against the finite dual in each parameter factor. -/
structure IsRightModule (b : D →ₐ[k] D ⊗[k] Coord k H) : Prop where
  action_one : ∀ x : D, coeff b.toLinearMap x 1 = x
  action_mul : ∀ (h j : H) (x : D),
    coeff b.toLinearMap (coeff b.toLinearMap x j) h = coeff b.toLinearMap x (h * j)
  preserves_one : ∀ (h : H) (x : D),
    counit (R := k) (coeff b.toLinearMap x h) = counit (R := k) x * counit (R := k) h
  preserves_mul : ∀ (h : H) (x : D),
    comul (R := k) (coeff b.toLinearMap x h) =
      TensorProduct.map (TensorProduct.lift (coeff b.toLinearMap).flip)
        (TensorProduct.lift (coeff b.toLinearMap).flip) (comul (h ⊗ₜ[k] x))

end

theorem main : ∀ (k H D : Type*) [Field k] [Ring H] [HopfAlgebra k H] [IsCocomm k H]
    [Module.Finite k H] [CommRing D] [HopfAlgebra k D] [IsCocomm k D]
    (f : H ⊗[k] D →ₗc[k] D), IsLeftModule f →
    ∃ b : D →ₐ[k] D ⊗[k] Coord k H, b.toLinearMap = alphaSharp f.toLinearMap ∧ IsRightModule b := by
  sorry

end OMA.S_mo_486692
