import Mathlib

/-!
# Lifting Galois groups to Witt vectors
Source: https://mathoverflow.net/questions/477224

For finite Galois L/K in characteristic p, the original Galois group acts as the
Galois group of the fraction field extension for both Cohen–Witt rings and ordinary
p-typical Witt rings. In both cases the action is the one induced by applying
each residue-field automorphism to the Witt coordinates.

The Cohen–Witt subring is defined from the truncated Witt rings of the iterated
Frobenius images by adjoining the Teichmüller lifts of the chosen p-basis. Membership
in this subring requires every truncation to belong to the corresponding generated
subring. The statement uses the strict p-ring properties of these rings stated in
the question: adic completeness and the identification of reduction modulo p
with the original field by the zeroth Witt coordinate. The extension uses the
image of the chosen p-basis, which the question explains is again a p-basis.

The target uses Mathlib's Galois group predicate on the fraction fields, with the
fraction-field action obtained by localization. For a finite acting group this
asserts the Galois extension with its canonical identification of automorphisms.
The comments cite background on the construction and do not answer either Galois
question. The theorem establishes the group identifications used for descent.
-/

namespace OMA.S_mo_477224

open Set
open scoped BigOperators

noncomputable def IsPBasis (p : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]
    (B : Set K) : Prop :=
  let F := (frobenius K p).fieldRange
  let monomial := fun e : {e : B →₀ ℕ // ∀ b, e b < p} ↦
    e.val.prod (fun b n ↦ (b : K) ^ n)
  LinearIndependent F monomial ∧ Submodule.span F (range monomial) = ⊤

noncomputable def cohenWitt (p : ℕ) {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    (B : Set K) : Subring (WittVector p K) :=
  ⨅ n : ℕ,
    (Subring.closure
      (range ((WittVector.truncate (n + 1)).comp (WittVector.map (iterateFrobenius K p n))) ∪
        (fun b ↦ WittVector.truncate (n + 1) (WittVector.teichmuller p b)) '' B)).comap
      (WittVector.truncate (n + 1))

noncomputable def cohenResidue (p : ℕ) {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    (B : Set K) : cohenWitt p B →+* K :=
  (WittVector.constantCoeff (p := p) (R := K)).comp (cohenWitt p B).subtype

noncomputable def HasStrictReduction (p : ℕ) {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    (B : Set K) : Prop :=
  let I : Ideal (cohenWitt p B) := Ideal.span {(p : cohenWitt p B)}
  Function.Surjective (cohenResidue p B) ∧
    RingHom.ker (cohenResidue p B) = I ∧ IsAdicComplete I (cohenWitt p B)

noncomputable def LiftsGaloisGroup (p : ℕ)
    {K L R S : Type*} [Field K] [Field L] [Algebra K L] [Fact p.Prime]
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (inR : R →+* WittVector p K) (inS : S →+* WittVector p L) : Prop :=
  ∃ (i : R →+* S) (hi : Function.Injective i),
    (∀ x, inS (i x) = WittVector.map (algebraMap K L) (inR x)) ∧
    ∃ act : MulSemiringAction (L ≃ₐ[K] L) S,
      (∀ (σ : L ≃ₐ[K] L) (x : S),
        inS (@SMul.smul _ _ act.toSMul σ x) = WittVector.map σ.toRingHom (inS x)) ∧
      letI : MulSemiringAction (L ≃ₐ[K] L) S := act
      letI : Algebra (FractionRing R) (FractionRing S) :=
        (IsFractionRing.map (K := FractionRing R) (L := FractionRing S) hi).toAlgebra
      letI := IsFractionRing.mulSemiringAction (L ≃ₐ[K] L) S (FractionRing S)
      IsGaloisGroup (L ≃ₐ[K] L) (FractionRing R) (FractionRing S)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [CharP K p] [CharP L p]
      [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      LiftsGaloisGroup p (RingHom.id (WittVector p K)) (RingHom.id (WittVector p L)) ∧
      ∀ (B : Set K) (_ : IsPBasis p K B) (_ : HasStrictReduction p B)
        (_ : HasStrictReduction p ((algebraMap K L) '' B)),
        LiftsGaloisGroup p (cohenWitt p B).subtype
          (cohenWitt p ((algebraMap K L) '' B)).subtype := by
  sorry

end OMA.S_mo_477224
