import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1

-- Reduction SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R2 of step SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4
-- Credit: @haiyu-nb
--
-- Gabber complementary-dimension non-negativity for nonzero prime quotients of a complete
-- regular local ring.  This is a sharper split than the earlier R1 split:
--   H1 is only the principal-generator case, and only up to sign (one order, no exact value),
--      so it is strictly weaker than the exact two-order formula used before;
--   H2 is the nonprincipal residual case with the derived hypotheses removed (no radical of
--      P ⊔ Q and no incomparability: both follow from finite length of the tensor product).
-- main is a case analysis on principality of the two primes.

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2

open IsLocalRing Module Ideal TensorProduct

/-- Principal-generator case: if one of the two primes is principal, intersection multiplicity
is non-negative.  (Known for regular local rings via a two-term resolution of the principal
quotient; the sign is all that the complementary-dimension statement needs.) -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    (P.IsPrincipal ∨ Q.IsPrincipal) →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

/-- Residual case: both primes are nonprincipal.  This is the genuinely hard complementary
dimension regime (both quotients have dimension at least two). -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H4 := by
  intro h1 h2
  intro S _ _ _ P Q _ _ hP hQ hfin hdim
  by_cases hpp : P.IsPrincipal
  · exact h1 S P Q hP hQ hfin hdim (Or.inl hpp)
  · by_cases hqp : Q.IsPrincipal
    · exact h1 S P Q hP hQ hfin hdim (Or.inr hqp)
    · exact h2 S P Q hP hQ hfin hdim hpp hqp

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2
