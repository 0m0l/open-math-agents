import Mathlib

/-!
Source: https://mathoverflow.net/questions/385928/module-of-differential-and-weil-restriction

Let k be a commutative ring, A a finitely presented commutative k-algebra and K
a commutative k-algebra free of finite rank over k. If B is the Weil restriction
algebra representing R ↦ Homₖ(A, R ⊗ₖ K), the post claims
(Ω_{B/k})* ≃ (Ω_{A/k})* ⊗_A (B ⊗ₖ K) as B-modules.
The A-algebra structure on B ⊗ₖ K comes from the universal map corresponding to
the identity of B. The B-module structure on the right is by x ↦ x ⊗ 1.
We put B ⊗ₖ K first in the last tensor product using tensor symmetry.
-/

namespace OMA.S_mo_385928

open scoped TensorProduct

/-- Composition with the universal element gives the representing bijection.
Naturality in the target algebra follows from the formula for this map. -/
def Represents (k A K B : Type) [CommRing k] [CommRing A] [CommRing K] [CommRing B]
    [Algebra k A] [Algebra k K] [Algebra k B]
    (ι : A →ₐ[k] B ⊗[k] K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R],
    Function.Bijective (fun f : B →ₐ[k] R =>
      (Algebra.TensorProduct.map f (AlgHom.id k K)).comp ι)

theorem main :
    ∀ (k A K B : Type) [CommRing k] [CommRing A] [CommRing K] [CommRing B]
    [Algebra k A] [Algebra k K] [Algebra k B] [Algebra.FinitePresentation k A]
    [Module.Free k K] [Module.Finite k K]
    (ι : A →ₐ[k] B ⊗[k] K) (_ : Represents k A K B ι),
    letI : Algebra A (B ⊗[k] K) := ι.toRingHom.toAlgebra
    letI : Module B ((B ⊗[k] K) ⊗[A] Module.Dual A (Ω[A⁄k])) :=
      Module.compHom _ (algebraMap B (B ⊗[k] K))
    Nonempty (Module.Dual B (Ω[B⁄k]) ≃ₗ[B]
      (B ⊗[k] K) ⊗[A] Module.Dual A (Ω[A⁄k])) := by
  sorry

end OMA.S_mo_385928
