import OMAReductions.R_mo_133771_R1

namespace OMA.R_mo_133771_R1_H2_R1

open AlgebraicGeometry CategoryTheory Limits
open OMA.S_mo_133771 (RatPts Div divDeg GalFixesPic ContinuousJacCocycle ArisesFromLocalPoint)

/-- Everywhere locally soluble curves outside the conic family. -/
def H1 : Prop :=
  ∀ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℚ))
    [IsProper sC] [SmoothOfRelativeDimension 1 sC] [GeometricallyIntegral sC]
    (D_P : Div sC ℚ),
    divDeg sC ℚ D_P = 1 →
    GalFixesPic sC ℚ D_P →
    IsEmpty (RatPts sC ℚ) →
    (∀ (q : ℕ) (_ : Fact q.Prime), Nonempty (RatPts sC (Padic q))) →
    Nonempty (RatPts sC ℝ) →
    ¬ (∃ (p : ℕ) (u : ℤ), p.Prime ∧ p ≠ 2 ∧ (∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) ∧
      (∀ (K : Type) [Field K] [CharZero K], Nonempty (RatPts sC K) →
        ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 - (u : K) * y ^ 2 = (p : K) * z ^ 2)) →
    ∃ n : ℕ, 0 < n ∧
      ∀ c : ContinuousJacCocycle sC n,
        (∃ (q : ℕ) (_ : Fact q.Prime),
          ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic q),
            ¬ ArisesFromLocalPoint sC (Padic q) D_P n ι c) ∨
        (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
          ¬ ArisesFromLocalPoint sC ℝ D_P n ι c)

/-- Locally insoluble curves outside the conic family (missing a `ℚ_q`- or `ℝ`-point). -/
def H2 : Prop :=
  ∀ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℚ))
    [IsProper sC] [SmoothOfRelativeDimension 1 sC] [GeometricallyIntegral sC]
    (D_P : Div sC ℚ),
    divDeg sC ℚ D_P = 1 →
    GalFixesPic sC ℚ D_P →
    IsEmpty (RatPts sC ℚ) →
    ((∃ (q : ℕ) (_ : Fact q.Prime), IsEmpty (RatPts sC (Padic q))) ∨
      IsEmpty (RatPts sC ℝ)) →
    ¬ (∃ (p : ℕ) (u : ℤ), p.Prime ∧ p ≠ 2 ∧ (∀ a : ZMod p, a ^ 2 ≠ (u : ZMod p)) ∧
      (∀ (K : Type) [Field K] [CharZero K], Nonempty (RatPts sC K) →
        ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 - (u : K) * y ^ 2 = (p : K) * z ^ 2)) →
    ∃ n : ℕ, 0 < n ∧
      ∀ c : ContinuousJacCocycle sC n,
        (∃ (q : ℕ) (_ : Fact q.Prime),
          ∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure (Padic q),
            ¬ ArisesFromLocalPoint sC (Padic q) D_P n ι c) ∨
        (∀ ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℝ,
          ¬ ArisesFromLocalPoint sC ℝ D_P n ι c)

theorem main : H1 → H2 → OMA.R_mo_133771_R1.H2 := by
  intro h1 h2 C sC _ _ _ D_P hdeg hfix hempty hnot
  by_cases hloc : (∀ (q : ℕ) (_ : Fact q.Prime), Nonempty (RatPts sC (Padic q))) ∧
      Nonempty (RatPts sC ℝ)
  · exact h1 C sC D_P hdeg hfix hempty hloc.1 hloc.2 hnot
  · have hfail : (∃ (q : ℕ) (_ : Fact q.Prime), IsEmpty (RatPts sC (Padic q))) ∨
        IsEmpty (RatPts sC ℝ) := by
      by_cases hp : ∀ (q : ℕ) (_ : Fact q.Prime), Nonempty (RatPts sC (Padic q))
      · right
        exact not_nonempty_iff.mp (fun hr => hloc ⟨hp, hr⟩)
      · left
        push Not at hp
        obtain ⟨q, hq, he⟩ := hp
        exact ⟨q, hq, he⟩
    exact h2 C sC D_P hdeg hfix hempty hfail hnot

end OMA.R_mo_133771_R1_H2_R1
