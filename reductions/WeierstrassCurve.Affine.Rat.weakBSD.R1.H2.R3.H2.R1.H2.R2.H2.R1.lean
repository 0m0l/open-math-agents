import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2_H2_R1

open ContinuousCohomology

def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (resH : continuousCohomology 1 E.galoisRepresentation →+
        continuousCohomology 1 (E.baseChange K).galoisRepresentation)
      (corH : continuousCohomology 1 (E.baseChange K).galoisRepresentation →+
        continuousCohomology 1 E.galoisRepresentation),
      (∀ x, corH (resH x) = Module.finrank ℚ K • x) →
      (∀ x ∈ E.tateShafarevich, resH x ∈ (E.baseChange K).tateShafarevich) →
      ∀ y ∈ (E.baseChange K).tateShafarevich, corH y ∈ E.tateShafarevich

def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (resH : continuousCohomology 1 E.galoisRepresentation →+
        continuousCohomology 1 (E.baseChange K).galoisRepresentation)
      (corH : continuousCohomology 1 (E.baseChange K).galoisRepresentation →+
        continuousCohomology 1 E.galoisRepresentation),
      (∀ x, corH (resH x) = Module.finrank ℚ K • x) →
      (∀ x ∈ E.tateShafarevich, resH x ∈ (E.baseChange K).tateShafarevich) →
      ∀ y ∈ (E.baseChange K).tateShafarevich, corH y ∈ E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 K _ hdeg E _ resH corH hcomp hres y hy
  rcases hdeg with h1d | h3d
  · exact h1 K h1d E resH corH hcomp hres y hy
  · exact h2 K h3d E resH corH hcomp hres y hy

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2_H2_R1
