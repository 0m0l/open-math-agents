import OMAReductions.R_mo_361229_R1

namespace OMA.R_mo_361229_R1_H3_R1

open Filter Topology OMA.S_mo_361229

/-- The logarithmic closed-point sum of a positive-relative-dimensional integral arithmetic
scheme has leading coefficient one on an integer open when all closed stalks have the
specified dimension. -/
def H1 : Prop := ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (k : ℕ), ringKrullDim A = ((k+1)+1 : ℕ) →
    (∀ m : MaximalSpectrum A, ringKrullDim (Localization.AtPrime m.asIdeal) = ((k+1)+1 : ℕ)) →
    ∃ w : ℤ, w ≠ 0 ∧
      let T := Localization.Away (w : A)
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum T,
        (Nat.card (T ⧸ m.asIdeal) : ℝ) ^ (-((((k+1)+1 : ℕ) : ℝ) + t))) / Real.log (1/t))
        (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- For isomorphic completions, unit leading coefficients on the source's integer opens
and the target's open pieces of irreducible components suffice for uniqueness of the
target component. Only models arising from the two rings enter the comparison. -/
def H2 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R],
    (profCompl R ≃+* profCompl S) →
    (∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A],
      ((∃ n : ℤ, Nonempty (A ≃+* Localization.Away (n : R))) ∨
      (∃ (n : ℤ) (P : minimalPrimes (Localization.Away (n : S)))
        (a : (Localization.Away (n : S)) ⧸ P.1), Nonempty (A ≃+* Localization.Away a))) →
      ∀ (k : ℕ), ringKrullDim A = ((k+1)+1 : ℕ) →
    (∀ m : MaximalSpectrum A, ringKrullDim (Localization.AtPrime m.asIdeal) = ((k+1)+1 : ℕ)) →
      ∃ w : ℤ, w ≠ 0 ∧
      let T := Localization.Away (w : A)
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum T,
        (Nat.card (T ⧸ m.asIdeal) : ℝ) ^ (-((((k+1)+1 : ℕ) : ℝ) + t))) / Real.log (1/t))
        (𝓝[>] (0 : ℝ)) (𝓝 1)) →
    Nat.card (minimalPrimes S) = 1

theorem main : H1 → H2 → OMA.R_mo_361229_R1.H3 := by
  intro mass comparison R S _ _ _ _ _ _ e
  apply comparison R S e
  intro A _ _ _ _ _ k hd hu
  exact mass A k hd hu

end OMA.R_mo_361229_R1_H3_R1
