import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∀ x : (E.baseChange K).tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 →
        ∃ k : ℕ, ∃ χ : (E.baseChange K).tateShafarevich →+ ZMod (2^k), χ x ≠ 0

def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∀ x : (E.baseChange K).tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 →
        ∃ k : ℕ, ∃ χ : (E.baseChange K).tateShafarevich →+ ZMod (2^k), χ x ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 K _ hdeg E _ htor x hx hne
  rcases hdeg with h1d | h3d
  · exact h1 K h1d E htor x hx hne
  · exact h2 K h3d E htor x hx hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R1
