import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1

/-!
# Strict vanishing for prime quotients, split by the characteristic of the residue field

Reduction of the step `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R1.H2`
-- the Roberts / Gillet-Soule vanishing theorem for prime quotients of a complete regular local
ring -- into the three cases of the equal-characteristic trichotomy, which are the three
genuinely different proofs of the theorem:

1. `H1`: equal characteristic (`ringChar` of the residue field vanishes in `S`). Here the Adams
   operation / Chern character argument (Gillet-Soule) runs inside the coefficient field.
2. `H2`: unramified mixed characteristic (`ringChar ≠ 0` but the prime is not in `m ^ 2`). The
   ring is a power series ring over an unramified Cohen ring, so the same argument applies after
   the Cohen presentation.
3. `H3`: ramified mixed characteristic (`ringChar ∈ m ^ 2`). The ring is a hypersurface quotient
   of a complete unramified regular local ring of dimension one higher (Cohen's structure
   theorem), and vanishing is transported across that hypersurface presentation.

Each case is strictly weaker than the statement being reduced, and the reduction itself is only
the case distinction on the characteristic of the residue field.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R2

open IsLocalRing
open scoped TensorProduct

/-- The equal characteristic case: `ringChar` of the residue field is zero in `S`. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) = 0 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The unramified mixed characteristic case: `ringChar` of the residue field is a nonzero
element of `S` outside the square of the maximal ideal. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∉ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The ramified mixed characteristic case: `ringChar` of the residue field is a nonzero element
of the square of the maximal ideal. -/
def H3 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 → H3 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2 := by
  intro h1 h2 h3 S _ _ _ P Q _ _ hfin hdim
  by_cases h0 : (ringChar (ResidueField S) : S) = 0
  · exact h1 S h0 P Q hfin hdim
  · by_cases hm : (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2
    · exact h3 S ⟨h0, hm⟩ P Q hfin hdim
    · exact h2 S ⟨h0, hm⟩ P Q hfin hdim

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1_H2_R2
