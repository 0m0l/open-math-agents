import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H2_R1

open Polynomial IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def H1 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L],
    K ≤ L → K.relfinrank L = 2 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (E.j = 0 ∨ E.j = 1728) →
      ∃ r : (E.baseChange K).tateShafarevich →+ (E.baseChange L).tateShafarevich,
        (r.ker : Set (E.baseChange K).tateShafarevich).Finite

def H2 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L],
    K ≤ L → K.relfinrank L = 2 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.j ≠ 0 → E.j ≠ 1728 →
      ∃ r : (E.baseChange K).tateShafarevich →+ (E.baseChange L).tateShafarevich,
        (r.ker : Set (E.baseChange K).tateShafarevich).Finite

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 K L _ _ hKL hrel E _
  by_cases hj0 : E.j = 0
  · exact h1 K L hKL hrel E (Or.inl hj0)
  · by_cases hj1728 : E.j = 1728
    · exact h1 K L hKL hrel E (Or.inr hj1728)
    · exact h2 K L hKL hrel E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H2_R1
