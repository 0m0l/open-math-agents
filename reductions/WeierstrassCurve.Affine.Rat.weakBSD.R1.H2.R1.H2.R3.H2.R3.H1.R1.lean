import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R3.H1.R1 split into CM j in {0, 1728} vs generic j over Q
-- Credit: @meat-daemon-404
-- Splits rational elliptic curve BSD substep into CM curves j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R3_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

-- H1: CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    (∀ (p : ℕ), p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    let A := continuousCohomology 1 E.galoisRepresentation
    ∀ n : ℕ, ∃ S : Finset A,
      S.card ≤ (if Module.finrank ℤ E.Point = 0 then 2 ^ (n + 1) else 1) ∧
      ∀ x : ℕ → A, (2 : ℕ) • x 0 = 0 →
        (∀ j, (2 : ℕ) • x (j + 1) = x j) → x n ∈ S

-- H2: Generic curves j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    (∀ (p : ℕ), p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    let A := continuousCohomology 1 E.galoisRepresentation
    ∀ n : ℕ, ∃ S : Finset A,
      S.card ≤ (if Module.finrank ℤ E.Point = 0 then 2 ^ (n + 1) else 1) ∧
      ∀ x : ℕ → A, (2 : ℕ) • x 0 = 0 →
        (∀ j, (2 : ℕ) • x (j + 1) = x j) → x n ∈ S

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R3_H1_R1
