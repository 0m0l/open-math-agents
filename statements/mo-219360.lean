import Mathlib

/-!
# Geometric meaning of conductor

Source: https://mathoverflow.net/questions/219360

For a finite affine morphism, the conductor from the image of the
base ring into the larger ring is the largest ideal contained in
that image. In the base ring it is the annihilator of the cokernel.
Its zero locus is precisely the support of the cokernel, so it
cuts out the locus where the inclusion into the finite algebra
fails to be an isomorphism for an injective map.
-/

namespace OMA.S_mo_219360

def conductor (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Ideal S where
  carrier := {s | ∀ t : S, s * t ∈ LinearMap.range (Algebra.linearMap R S)}
  zero_mem' t := by simp
  add_mem' h₁ h₂ t := by simpa [add_mul] using Submodule.add_mem _ (h₁ t) (h₂ t)
  smul_mem' c s hs t := by simpa [smul_eq_mul, mul_left_comm, mul_assoc] using hs (c * t)

theorem main : ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S],
    let A := LinearMap.range (Algebra.linearMap R S)
    let I := conductor R S
    let J := I.comap (algebraMap R S)
    (∀ D : Ideal S, D ≤ I ↔ ∀ x ∈ D, x ∈ A) ∧
    J = Module.annihilator R (S ⧸ A) ∧
    PrimeSpectrum.zeroLocus (J : Set R) = Module.support R (S ⧸ A) := by
  sorry

end OMA.S_mo_219360
