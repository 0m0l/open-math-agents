import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2

open IsLocalRing ClosedPointDimension

-- Reduction SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R2.H1.R1
-- Credit: @subagent-reductions
--
-- The step says that the intersection multiplicity of the residue field with a nonzero prime
-- quotient vanishes, in both orders.  The two orders are independent and `main` recovers the
-- conjunction, so the split is lossless.  No `∃`-constant.

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2_H1_R1

/-- Vanishing in the first order. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    ∀ (P : Ideal S) [P.IsPrime], P ≠ ⊥ →
      Module.intersectionMultiplicity S (S ⧸ maximalIdeal S) (S ⧸ P) = 0

/-- Vanishing in the reverse order. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    ∀ (P : Ideal S) [P.IsPrime], P ≠ ⊥ →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ maximalIdeal S) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2.H1 := by
  intro h1 h2 S hComm hReg hAdic P hP hne
  exact ⟨h1 S P hne, h2 S P hne⟩

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R2_H1_R1
