import Mathlib

/-! # Dual Steenrod squares
Source: https://mathoverflow.net/questions/328668

The proposed dual of the diagonal would have to send a tensor of two
homology classes a,b to a class whose evaluation on x is a(x)b(x).
Here finite-dimensional cohomology is V and homology is its linear dual.
A linear map out of the tensor product is equivalently a bilinear map.
This states the existence of the proposed D, already on its (n,n) summand.
-/
namespace OMA.S_mo_328668

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
      [FiniteDimensional (ZMod 2) V],
    ∃ D : Module.Dual (ZMod 2) V →ₗ[ZMod 2]
        Module.Dual (ZMod 2) V →ₗ[ZMod 2] Module.Dual (ZMod 2) V,
      ∀ (a b : Module.Dual (ZMod 2) V) (x : V),
        D a b x = a x * b x := by sorry

end OMA.S_mo_328668
