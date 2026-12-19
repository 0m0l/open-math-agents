import Mathlib

/-!
# Ring-valued points of locally ringed spaces

Source: https://mathoverflow.net/questions/10125
Question by Martin Brandenburg.
Credit: MattGaiser

Formalization notes: The question asks for nonfaithfulness and explicitly
suggests one-point locally ringed spaces associated to local rings. A map
from Spec R to such a space with local ring B is exactly a ring homomorphism
B to R sending every element of the maximal ideal of B into the nilradical
of R. Thus two distinct local homomorphisms A to B that become equal after
composition with every such test map give precisely the requested example.
All commutative test rings are quantified over an arbitrary universe.
-/

universe u

namespace OMA.S_mo_10125

theorem main : ∃ (A B : CommRingCat.{0}) (hA : IsLocalRing A) (hB : IsLocalRing B),
    letI : IsLocalRing B := hB
    ∃ (f g : A →+* B), f ≠ g ∧ IsLocalHom f ∧ IsLocalHom g ∧
      ∀ (R : CommRingCat.{u}) (φ : B →+* R),
        (∀ a ∈ IsLocalRing.maximalIdeal B, IsNilpotent (φ a)) → φ.comp f = φ.comp g := by
  sorry

end OMA.S_mo_10125
